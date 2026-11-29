const http = require('http');
const https = require('https');
const fs = require('fs');
const path = require('path');

const PORT = process.env.PORT || 3000;
const STATE_FILE = path.join(__dirname, 'radar_state.json');
const HTML_FILE = path.join(__dirname, 'index.html');
const FALLBACK_POLL_MS = 1000;
const WAKE_GRACE_MS = 20000;
const GAP_THRESHOLD_MS = 5000;
const SELF_PING_MS = 10 * 60 * 1000;
const WS_RECONNECT_MS = 2000;
const MAX_OPEN_SLIPPAGE_PCT = 0.0005;
const MAX_REENTRIES_PER_PERIOD = 2;

const BINANCE_ENDPOINTS = [
    'https://data-api.binance.vision',
    'https://api-gcp.binance.com',
    'https://api1.binance.com',
    'https://api.binance.com'
];

const BINANCE_WS_ENDPOINTS = [
    'wss://data-stream.binance.vision/stream',
    'wss://stream.binance.com:9443/stream'
];

const PAPER_TARGETS = {
    BTCUSDT: { label: 'BTC', timeframe: '1h', qty: 1, tpUsd: 200, minTrailPeakUsd: 15 },
    ETHUSDT: { label: 'ETH', timeframe: '1d', qty: 1, tpUsd: 10, minTrailPeakUsd: 1.5 },
    BNBUSDT: { label: 'BNB', timeframe: '1d', qty: 1, tpUsd: 10, minTrailPeakUsd: 1.5 }
};

const SYMBOLS = Object.keys(PAPER_TARGETS);

const DEFAULT_SETTINGS = {
    trailGuard: true,
    rebreakGuard: true,
    closeAtHourEnd: true,
    closeAtFirstRes: true
};

let lastPollAt = Date.now();
let graceUntil = Date.now() + WAKE_GRACE_MS;
let ws = null;
let wsEndpointIndex = 0;
let wsReconnectTimer = null;
let lastWsMessageAt = 0;

const symbolResistanceCache = {
    BTCUSDT: { periodOpenTime: null, firstRes: null },
    ETHUSDT: { periodOpenTime: null, firstRes: null },
    BNBUSDT: { periodOpenTime: null, firstRes: null }
};

const latestPeriodCandle = {
    BTCUSDT: null,
    ETHUSDT: null,
    BNBUSDT: null
};

function createFreshWatcher() {
    return {
        timeframe: null,
        periodOpenTime: null,
        dippedBelowOpen: false,
        liveDippedBelowOpen: false,
        armedForReclaim: false,
        reentryHighPrice: null,
        reentryCount: 0,
        buyDominant: false,
        cycleCount: 0,
        lastSkipReason: null,
        lastTickCheck: null
    };
}

function getUtcDayKey() {
    return new Date().toISOString().slice(0, 10);
}

function createFreshState(settings = DEFAULT_SETTINGS) {
    return {
        dayKey: getUtcDayKey(),
        trades: [],
        settings: Object.assign({}, DEFAULT_SETTINGS, settings),
        prices: { BTCUSDT: null, ETHUSDT: null, BNBUSDT: null },
        resistances: { BTCUSDT: null, ETHUSDT: null, BNBUSDT: null },
        watchers: {
            BTCUSDT: createFreshWatcher(),
            ETHUSDT: createFreshWatcher(),
            BNBUSDT: createFreshWatcher()
        }
    };
}

function loadState() {
    const today = getUtcDayKey();
    try {
        if (fs.existsSync(STATE_FILE)) {
            const raw = JSON.parse(fs.readFileSync(STATE_FILE, 'utf8'));
            if (raw && raw.dayKey === today && Array.isArray(raw.trades)) {
                const baseWatchers = createFreshState().watchers;
                const mergedWatchers = {};
                SYMBOLS.forEach(s => {
                    mergedWatchers[s] = Object.assign({}, baseWatchers[s], (raw.watchers && raw.watchers[s]) || {});
                });
                return Object.assign(createFreshState(raw.settings), raw, {
                    dayKey: today,
                    settings: Object.assign({}, DEFAULT_SETTINGS, raw.settings || {}),
                    prices: Object.assign({ BTCUSDT: null, ETHUSDT: null, BNBUSDT: null }, raw.prices || {}),
                    resistances: Object.assign({ BTCUSDT: null, ETHUSDT: null, BNBUSDT: null }, raw.resistances || {}),
                    watchers: mergedWatchers
                });
            }
        }
    } catch (err) {
        console.error('Error loading radar_state.json:', err.message);
    }
    const fresh = createFreshState();
    saveState(fresh);
    return fresh;
}

function saveState(stateObj) {
    try {
        fs.writeFileSync(STATE_FILE, JSON.stringify(stateObj, null, 2), 'utf8');
    } catch (err) {
        console.error('Error saving radar_state.json:', err.message);
    }
}

let state = loadState();

function ensureDay() {
    const today = getUtcDayKey();
    if (state.dayKey !== today) {
        state = createFreshState(state.settings);
        saveState(state);
    }
}

function calcCandleVolumesFromValues(open, high, low, close, totalVol) {
    const vol = Number(totalVol) || 0;
    const h = Number(high);
    const l = Number(low);
    const c = Number(close);
    const range = h - l;
    const ratio = range === 0 ? 0.5 : (c - l) / range;
    const buyVol = vol * ratio;
    const sellVol = vol - buyVol;
    return { totalVol: vol, buyVol, sellVol };
}

function calcFirstResistanceFromHistory(klines) {
    if (!Array.isArray(klines) || klines.length < 5) return null;
    const curr = klines[klines.length - 1];
    const closed = klines.slice(0, -1);
    const openPrice = parseFloat(curr[1]);
    if (!Number.isFinite(openPrice)) return null;

    const bearPushes = [];
    const allPushes = [];

    closed.forEach(c => {
        const o = parseFloat(c[1]);
        const h = parseFloat(c[2]);
        const close = parseFloat(c[4]);
        const push = Math.max(0, h - o);
        allPushes.push(push);
        if (close < o) {
            bearPushes.push(push);
        }
    });

    const avgAllPush = allPushes.reduce((a, b) => a + b, 0) / Math.max(1, allPushes.length);
    const avgBearPush = bearPushes.length
        ? bearPushes.reduce((a, b) => a + b, 0) / bearPushes.length
        : avgAllPush * 0.4;

    return Number((openPrice + avgBearPush).toFixed(4));
}

function noteTickGap() {
    const nowMs = Date.now();
    if ((nowMs - lastPollAt) > GAP_THRESHOLD_MS) {
        graceUntil = nowMs + WAKE_GRACE_MS;
        Object.keys(state.watchers || {}).forEach(sym => {
            if (state.watchers[sym]) {
                state.watchers[sym].liveDippedBelowOpen = false;
                state.watchers[sym].armedForReclaim = false;
                state.watchers[sym].reentryHighPrice = null;
            }
        });
    }
    lastPollAt = nowMs;
}

async function fetchKlinesWithFallback(sym, interval = '1h', limit = 26) {
    for (const baseUrl of BINANCE_ENDPOINTS) {
        try {
            const controller = new AbortController();
            const timer = setTimeout(() => controller.abort(), 2000);
            let resp;
            try {
                resp = await fetch(`${baseUrl}/api/v3/klines?symbol=${sym}&interval=${interval}&limit=${limit}`, { signal: controller.signal });
            } finally {
                clearTimeout(timer);
            }
            if (resp.status === 451 || resp.status === 403) {
                continue;
            }
            if (!resp.ok) {
                continue;
            }
            const data = await resp.json();
            if (Array.isArray(data) && data.length > 0) {
                return data;
            }
        } catch (err) {
            // جرب النقطة البديلة التالية بسرعة
        }
    }
    return null;
}

async function refreshResistanceForSymbol(sym, expectedOpenTime) {
    const cfg = PAPER_TARGETS[sym];
    if (!cfg) return null;
    const cache = symbolResistanceCache[sym];
    if (cache && cache.periodOpenTime === expectedOpenTime && Number.isFinite(cache.firstRes)) {
        return cache.firstRes;
    }
    const data = await fetchKlinesWithFallback(sym, cfg.timeframe, 26);
    if (!data || data.length < 5) return cache ? cache.firstRes : null;
    const curr = data[data.length - 1];
    const openTime = Number(curr[0]);
    const firstRes = calcFirstResistanceFromHistory(data);
    if (Number.isFinite(firstRes)) {
        symbolResistanceCache[sym] = { periodOpenTime: openTime, firstRes };
        state.resistances[sym] = firstRes;
    }
    return firstRes;
}

function processSymbolTickData(sym, tick) {
    ensureDay();
    const cfg = PAPER_TARGETS[sym];
    if (!cfg || !tick) return;

    const isDaily = cfg.timeframe === '1d';
    const periodOpenTime = Number(tick.periodOpenTime);
    const openPrice = parseFloat(tick.openPrice);
    const actualHigh = parseFloat(tick.actualHigh);
    const actualLow = parseFloat(tick.actualLow);
    const currPrice = parseFloat(tick.currPrice);
    if (!Number.isFinite(currPrice) || !Number.isFinite(openPrice)) return;

    const vols = calcCandleVolumesFromValues(openPrice, actualHigh, actualLow, currPrice, tick.totalVol);

    state.prices[sym] = currPrice;

    const resCache = symbolResistanceCache[sym];
    if (!resCache || resCache.periodOpenTime !== periodOpenTime || !Number.isFinite(resCache.firstRes)) {
        refreshResistanceForSymbol(sym, periodOpenTime).catch(() => {});
    }
    const firstResistance = (resCache && resCache.periodOpenTime === periodOpenTime && Number.isFinite(resCache.firstRes))
        ? resCache.firstRes
        : state.resistances[sym];

    if (!state.watchers[sym]) {
        state.watchers[sym] = createFreshWatcher();
    }

    if (state.watchers[sym].periodOpenTime !== periodOpenTime || state.watchers[sym].timeframe !== cfg.timeframe) {
        const freshW = createFreshWatcher();
        freshW.timeframe = cfg.timeframe;
        freshW.periodOpenTime = periodOpenTime;
        state.watchers[sym] = freshW;
    }
    const w = state.watchers[sym];

    const nowMs = Date.now();
    const now = new Date(nowMs);
    const isNearPeriodEnd = isDaily
        ? (now.getUTCHours() === 23 && now.getUTCMinutes() === 59 && now.getUTCSeconds() >= 55)
        : (now.getUTCMinutes() === 59 && now.getUTCSeconds() >= 55);
    const isInGrace = nowMs < graceUntil;
    const settings = Object.assign({}, DEFAULT_SETTINGS, state.settings || {});
    const buyHigherThanSell = vols.buyVol > vols.sellVol;
    w.buyDominant = buyHigherThanSell;

    const belowOpenNow = currPrice < openPrice;
    if (actualLow < openPrice || belowOpenNow) {
        w.dippedBelowOpen = true;
    }

    if (belowOpenNow) {
        w.reentryHighPrice = null;
        if (!isInGrace) {
            w.liveDippedBelowOpen = true;
            w.armedForReclaim = true;
        }
    }

    let changed = false;

    state.trades.forEach(t => {
        if (t.symbol === sym && t.status === 'OPEN') {
            const floatingPnl = (currPrice - t.entryPrice) * t.qty;

            if (typeof t.peakPnl !== 'number' || floatingPnl > t.peakPnl) {
                t.peakPnl = floatingPnl;
                changed = true;
            }

            // 1) إغلاق فوري عند تحقيق الهدف الكامل
            if (floatingPnl >= t.tpUsd) {
                t.status = 'CLOSED';
                t.closeReason = 'هدف كامل';
                t.exitPrice = currPrice;
                t.realizedPnl = cfg.tpUsd;
                t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                w.armedForReclaim = false;
                w.reentryHighPrice = null;
                changed = true;
                return;
            }

            // 2) إغلاق تلقائي فوري عند وصول السعر إلى أول مقاومة في الفترة الحالية (يُطبق على BTC الساعة؛ ولليومي فقط إذا كان مفعلاً)
            if (!isDaily && settings.closeAtFirstRes && Number.isFinite(firstResistance) && currPrice >= firstResistance) {
                t.status = 'CLOSED';
                t.closeReason = `وصول المقاومة الأولى ($${Number(firstResistance).toFixed(2)})`;
                t.exitPrice = currPrice;
                t.realizedPnl = Number(floatingPnl.toFixed(2));
                t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                w.armedForReclaim = false;
                w.reentryHighPrice = null;
                changed = true;
                return;
            }

            // 3) إغلاق تلقائي إذا تراجع الربح إلى 50% من أعلى ربح (بعد تجاوز الحد الأدنى للربح)
            const minTrailPeak = cfg.minTrailPeakUsd || 0;
            if (settings.trailGuard && t.peakPnl >= minTrailPeak && t.peakPnl > 0) {
                const halfTarget = t.peakPnl * 0.5;
                if (floatingPnl <= halfTarget) {
                    const highReachedPrice = Math.max(currPrice, t.entryPrice + (t.peakPnl / t.qty));
                    t.status = 'CLOSED';
                    t.closeReason = `إغلاق 50% (قمة $${t.peakPnl.toFixed(2)} ← حد $${halfTarget.toFixed(2)})`;
                    t.exitPrice = currPrice;
                    t.realizedPnl = Number(floatingPnl.toFixed(2));
                    t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                    w.armedForReclaim = false;
                    if (!isDaily && !belowOpenNow && !isInGrace && w.reentryCount < MAX_REENTRIES_PER_PERIOD) {
                        w.reentryHighPrice = Math.max(w.reentryHighPrice || 0, highReachedPrice);
                    }
                    changed = true;
                    return;
                }
            }

            // 4) حماية عند التراجع تحت الافتتاح (الساعة لـ BTC، أو الافتتاح اليومي لـ ETH و BNB)
            if (settings.rebreakGuard && belowOpenNow) {
                t.status = 'CLOSED';
                t.closeReason = isDaily ? 'تراجع تحت الافتتاح اليومي (حماية)' : 'تراجع تحت الافتتاح (حماية)';
                t.exitPrice = currPrice;
                t.realizedPnl = Number(floatingPnl.toFixed(2));
                t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                w.reentryHighPrice = null;
                w.liveDippedBelowOpen = !isInGrace;
                w.armedForReclaim = !isInGrace;
                changed = true;
                return;
            }

            // 5) إغلاق نهاية الفترة إذا كان مفعلاً
            if (settings.closeAtHourEnd && isNearPeriodEnd) {
                t.status = 'CLOSED';
                t.closeReason = isDaily ? 'نهاية اليوم' : 'نهاية الساعة';
                t.exitPrice = currPrice;
                t.realizedPnl = Number(floatingPnl.toFixed(2));
                t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                w.armedForReclaim = false;
                w.reentryHighPrice = null;
                changed = true;
            }
        }
    });

    const hasOpenTradeForSymbol = state.trades.some(t => t.symbol === sym && t.status === 'OPEN');
    const reclaimedOpenAbove = w.liveDippedBelowOpen && currPrice >= openPrice;
    const brokeReentryHigh = !isDaily && typeof w.reentryHighPrice === 'number' && w.reentryHighPrice > 0 && currPrice >= w.reentryHighPrice && currPrice > openPrice && buyHigherThanSell;
    const alreadyAtOrAboveFirstRes = !isDaily && settings.closeAtFirstRes && Number.isFinite(firstResistance) && currPrice >= firstResistance;

    w.lastTickCheck = {
        time: now.toISOString(),
        timeframe: cfg.timeframe,
        openPrice,
        firstResistance,
        actualLow,
        actualHigh,
        currPrice,
        dippedBelowOpen: w.dippedBelowOpen,
        liveDippedBelowOpen: w.liveDippedBelowOpen,
        armedForReclaim: w.armedForReclaim,
        reentryHighPrice: w.reentryHighPrice,
        reentryCount: w.reentryCount,
        reclaimedOpenAbove,
        brokeReentryHigh,
        isInGrace,
        hasOpenTradeForSymbol
    };

    const canOpenFromReclaim = w.armedForReclaim && reclaimedOpenAbove;
    const canOpenFromReentry = !isDaily && !w.armedForReclaim && brokeReentryHigh && w.reentryCount < MAX_REENTRIES_PER_PERIOD;

    if (!hasOpenTradeForSymbol && !isInGrace && (canOpenFromReclaim || canOpenFromReentry) && !alreadyAtOrAboveFirstRes && currPrice > 0 && !isNearPeriodEnd) {
        const isReentry = canOpenFromReentry;
        w.armedForReclaim = false;
        w.liveDippedBelowOpen = false;
        if (isReentry) {
            w.reentryHighPrice = null;
            w.reentryCount += 1;
        }
        w.cycleCount += 1;
        w.lastSkipReason = null;

        let entryPrice = currPrice;
        if (!isReentry) {
            const maxSlippage = openPrice * MAX_OPEN_SLIPPAGE_PCT;
            entryPrice = (currPrice - openPrice) <= maxSlippage ? openPrice : currPrice;
        }
        const targetPrice = entryPrice + (cfg.tpUsd / cfg.qty);

        state.trades.unshift({
            id: `${sym}_${cfg.timeframe}_${periodOpenTime}_${w.cycleCount}_${Date.now()}`,
            symbol: sym,
            label: cfg.label,
            timeframe: cfg.timeframe,
            side: 'BUY',
            qty: cfg.qty,
            cycle: w.cycleCount,
            isReentry,
            periodOpenTime,
            openPrice,
            firstResistance,
            entryPrice,
            targetPrice,
            tpUsd: cfg.tpUsd,
            peakPnl: 0,
            status: 'OPEN',
            closeReason: null,
            openedAt: new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' }),
            closedAt: null,
            exitPrice: null,
            realizedPnl: null
        });
        changed = true;
        console.log(`[OPEN:${cfg.timeframe}${isReentry ? ':REENTRY' : ''}] ${sym} cycle #${w.cycleCount} at ${entryPrice} (live tick: ${currPrice}, open: ${openPrice})`);
    } else if (!hasOpenTradeForSymbol && currPrice >= openPrice) {
        const reasons = [];
        if (isInGrace) reasons.push('wake_grace');
        if (!w.liveDippedBelowOpen && !w.reentryHighPrice) reasons.push('no_live_dip_below_open');
        if (!w.armedForReclaim && !w.reentryHighPrice) reasons.push('not_armed');
        if (alreadyAtOrAboveFirstRes) reasons.push('at_or_above_first_res');
        if (isNearPeriodEnd) reasons.push('near_period_end');
        if (reasons.length) w.lastSkipReason = reasons.join(',');
    }

    if (changed) {
        saveState(state);
    }
}

function processSymbolKlines(sym, klines) {
    if (!Array.isArray(klines) || klines.length < 1) return;
    const currKline = klines[klines.length - 1];
    if (klines.length >= 5) {
        const firstRes = calcFirstResistanceFromHistory(klines);
        if (Number.isFinite(firstRes)) {
            symbolResistanceCache[sym] = {
                periodOpenTime: Number(currKline[0]),
                firstRes
            };
            state.resistances[sym] = firstRes;
        }
    }
    const tickObj = {
        periodOpenTime: Number(currKline[0]),
        openPrice: parseFloat(currKline[1]),
        actualHigh: parseFloat(currKline[2]),
        actualLow: parseFloat(currKline[3]),
        currPrice: parseFloat(currKline[4]),
        totalVol: parseFloat(currKline[5])
    };
    latestPeriodCandle[sym] = Object.assign({}, tickObj);
    processSymbolTickData(sym, tickObj);
}

let isPolling = false;
async function pollAllSymbols(forceEvenIfWsActive = false) {
    if (isPolling) return;
    const wsHealthy = ws && ws.readyState === 1 && (Date.now() - lastWsMessageAt) < 4000;
    if (wsHealthy && !forceEvenIfWsActive) return;

    isPolling = true;
    try {
        noteTickGap();
        await Promise.all(SYMBOLS.map(async (sym) => {
            const cfg = PAPER_TARGETS[sym];
            const data = await fetchKlinesWithFallback(sym, cfg.timeframe, 26);
            if (data) {
                processSymbolKlines(sym, data);
            }
        }));
    } catch (err) {
        console.error('Binance poll error:', err.message);
    } finally {
        isPolling = false;
    }
}

function scheduleWsReconnect() {
    if (wsReconnectTimer) return;
    wsReconnectTimer = setTimeout(() => {
        wsReconnectTimer = null;
        connectBinanceWebSocket();
    }, WS_RECONNECT_MS);
}

function connectBinanceWebSocket() {
    if (typeof globalThis.WebSocket !== 'function') {
        console.log('Global WebSocket unavailable, using REST fallback');
        return;
    }

    const baseWs = BINANCE_WS_ENDPOINTS[wsEndpointIndex % BINANCE_WS_ENDPOINTS.length];
    const klineStreams = SYMBOLS.map(s => `${s.toLowerCase()}@kline_${PAPER_TARGETS[s].timeframe}`);
    const tradeStreams = SYMBOLS.map(s => `${s.toLowerCase()}@aggTrade`);
    const url = `${baseWs}?streams=${[...klineStreams, ...tradeStreams].join('/')}`;

    try {
        if (ws) {
            try { ws.close(); } catch (e) {}
            ws = null;
        }

        const socket = new globalThis.WebSocket(url);
        ws = socket;

        socket.addEventListener('open', () => {
            wsReconnectTimer = null;
            lastWsMessageAt = Date.now();
            console.log(`[WS] Connected (1h BTC + 1d ETH/BNB + aggTrade) to ${baseWs}`);
        });

        socket.addEventListener('message', (event) => {
            try {
                lastWsMessageAt = Date.now();
                noteTickGap();
                const msg = JSON.parse(event.data);
                const data = msg && msg.data;
                if (!data || !data.s) return;

                const sym = String(data.s).toUpperCase();
                const cfg = PAPER_TARGETS[sym];
                if (!cfg) return;

                if (data.e === 'kline' && data.k) {
                    const k = data.k;
                    if (k.i !== cfg.timeframe) return;
                    latestPeriodCandle[sym] = {
                        periodOpenTime: Number(k.t),
                        openPrice: parseFloat(k.o),
                        actualHigh: parseFloat(k.h),
                        actualLow: parseFloat(k.l),
                        currPrice: parseFloat(k.c),
                        totalVol: parseFloat(k.v)
                    };
                    processSymbolTickData(sym, latestPeriodCandle[sym]);
                    return;
                }

                if (data.e === 'aggTrade' && latestPeriodCandle[sym]) {
                    const tradePrice = parseFloat(data.p);
                    if (!Number.isFinite(tradePrice)) return;
                    const c = latestPeriodCandle[sym];
                    c.currPrice = tradePrice;
                    if (tradePrice > c.actualHigh) c.actualHigh = tradePrice;
                    if (tradePrice < c.actualLow) c.actualLow = tradePrice;
                    processSymbolTickData(sym, c);
                }
            } catch (e) {
                // تجاهل رسائل غير صالحة
            }
        });

        socket.addEventListener('error', () => {
            wsEndpointIndex += 1;
            scheduleWsReconnect();
        });

        socket.addEventListener('close', () => {
            if (ws === socket) ws = null;
            wsEndpointIndex += 1;
            scheduleWsReconnect();
        });
    } catch (err) {
        wsEndpointIndex += 1;
        scheduleWsReconnect();
    }
}

function startKeepAlivePing() {
    const publicUrl = process.env.RENDER_EXTERNAL_URL;
    if (!publicUrl) return;
    setInterval(() => {
        try {
            https.get(`${publicUrl}/api/radar`, (res) => {
                res.resume();
            }).on('error', () => {});
        } catch (e) {}
    }, SELF_PING_MS);
}

function sendJson(res, statusCode, payload) {
    res.writeHead(statusCode, {
        'Content-Type': 'application/json; charset=utf-8',
        'Access-Control-Allow-Origin': '*',
        'Access-Control-Allow-Methods': 'GET, POST, OPTIONS',
        'Access-Control-Allow-Headers': 'Content-Type'
    });
    res.end(JSON.stringify(payload));
}

const server = http.createServer((req, res) => {
    if (req.method === 'OPTIONS') {
        res.writeHead(204, {
            'Access-Control-Allow-Origin': '*',
            'Access-Control-Allow-Methods': 'GET, POST, OPTIONS',
            'Access-Control-Allow-Headers': 'Content-Type'
        });
        return res.end();
    }

    if (req.url === '/' && req.method === 'GET' && fs.existsSync(HTML_FILE)) {
        res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
        return fs.createReadStream(HTML_FILE).pipe(res);
    }

    if (req.url === '/api/radar' && req.method === 'GET') {
        ensureDay();
        return sendJson(res, 200, {
            dayKey: state.dayKey,
            trades: state.trades,
            settings: state.settings,
            prices: state.prices,
            resistances: state.resistances,
            watchers: state.watchers
        });
    }

    if (req.url === '/api/radar' && req.method === 'POST') {
        let body = '';
        req.on('data', chunk => { body += chunk.toString(); });
        req.on('end', () => {
            try {
                ensureDay();
                const parsed = body ? JSON.parse(body) : {};
                if (parsed.action === 'reset') {
                    state = createFreshState(parsed.settings || state.settings);
                    saveState(state);
                } else if (parsed.action === 'settings' && parsed.settings) {
                    state.settings = Object.assign({}, DEFAULT_SETTINGS, parsed.settings);
                    saveState(state);
                }
                return sendJson(res, 200, {
                    dayKey: state.dayKey,
                    trades: state.trades,
                    settings: state.settings,
                    prices: state.prices,
                    resistances: state.resistances,
                    watchers: state.watchers
                });
            } catch (err) {
                return sendJson(res, 400, { error: 'Invalid JSON' });
            }
        });
        return;
    }

    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Not Found');
});

server.listen(PORT, () => {
    console.log(`Hour Radar Server running on http://localhost:${PORT}`);
    pollAllSymbols(true);
    connectBinanceWebSocket();
    setInterval(() => pollAllSymbols(false), FALLBACK_POLL_MS);
    startKeepAlivePing();
});
