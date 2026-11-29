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
const COOLDOWN_MS = 60000;
const CONFIRM_TICKS_REQUIRED = 2;
const MAX_SYMBOL_PRICE_USD = 1.0;
const MAX_TRADES_PER_PERIOD = 1;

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

// دخول واحد كحد أقصى يومياً لكل عملة (<= $1) بقيمة صفقة $1,000
const PAPER_TARGETS = {
    DOGEUSDT: { label: 'DOGE', timeframe: '1d', notionalUsd: 1000, tpUsd: 70, minTrailPeakUsd: 15, maxPriceUsd: MAX_SYMBOL_PRICE_USD, maxTradesPerPeriod: MAX_TRADES_PER_PERIOD },
    ADAUSDT: { label: 'ADA', timeframe: '1d', notionalUsd: 1000, tpUsd: 70, minTrailPeakUsd: 15, maxPriceUsd: MAX_SYMBOL_PRICE_USD, maxTradesPerPeriod: MAX_TRADES_PER_PERIOD },
    TRXUSDT: { label: 'TRX', timeframe: '1d', notionalUsd: 1000, tpUsd: 70, minTrailPeakUsd: 15, maxPriceUsd: MAX_SYMBOL_PRICE_USD, maxTradesPerPeriod: MAX_TRADES_PER_PERIOD }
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

const symbolResistanceCache = {};
const latestPeriodCandle = {};

SYMBOLS.forEach(s => {
    symbolResistanceCache[s] = { periodOpenTime: null, firstRes: null };
    latestPeriodCandle[s] = null;
});

function createFreshWatcher() {
    return {
        timeframe: null,
        periodOpenTime: null,
        dippedBelowOpen: false,
        liveDippedBelowOpen: false,
        armedForReclaim: false,
        reclaimConfirmTicks: 0,
        reentryHighPrice: null,
        reentryCount: 0,
        buyDominant: false,
        cycleCount: 0,
        lastCloseAt: 0,
        lastSkipReason: null,
        lastTickCheck: null
    };
}

function getUtcDayKey() {
    return new Date().toISOString().slice(0, 10);
}

function buildEmptyMap() {
    const obj = {};
    SYMBOLS.forEach(s => { obj[s] = null; });
    return obj;
}

function buildEmptyWatchers() {
    const obj = {};
    SYMBOLS.forEach(s => { obj[s] = createFreshWatcher(); });
    return obj;
}

function createFreshState(settings = DEFAULT_SETTINGS) {
    return {
        dayKey: getUtcDayKey(),
        trades: [],
        settings: Object.assign({}, DEFAULT_SETTINGS, settings),
        prices: buildEmptyMap(),
        resistances: buildEmptyMap(),
        watchers: buildEmptyWatchers()
    };
}

function loadState() {
    const today = getUtcDayKey();
    try {
        if (fs.existsSync(STATE_FILE)) {
            const raw = JSON.parse(fs.readFileSync(STATE_FILE, 'utf8'));
            if (raw && raw.dayKey === today && Array.isArray(raw.trades)) {
                const baseWatchers = buildEmptyWatchers();
                const mergedWatchers = {};
                SYMBOLS.forEach(s => {
                    mergedWatchers[s] = Object.assign({}, baseWatchers[s], (raw.watchers && raw.watchers[s]) || {});
                });
                const filteredTrades = raw.trades.filter(t => t && SYMBOLS.includes(t.symbol));
                return Object.assign(createFreshState(raw.settings), raw, {
                    dayKey: today,
                    trades: filteredTrades,
                    settings: Object.assign({}, DEFAULT_SETTINGS, raw.settings || {}),
                    prices: Object.assign(buildEmptyMap(), raw.prices || {}),
                    resistances: Object.assign(buildEmptyMap(), raw.resistances || {}),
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

    return Number((openPrice + avgBearPush).toFixed(6));
}

function noteTickGap() {
    const nowMs = Date.now();
    if ((nowMs - lastPollAt) > GAP_THRESHOLD_MS) {
        graceUntil = nowMs + WAKE_GRACE_MS;
        Object.keys(state.watchers || {}).forEach(sym => {
            if (state.watchers[sym]) {
                state.watchers[sym].liveDippedBelowOpen = false;
                state.watchers[sym].armedForReclaim = false;
                state.watchers[sym].reclaimConfirmTicks = 0;
                state.watchers[sym].reentryHighPrice = null;
            }
        });
    }
    lastPollAt = nowMs;
}

async function fetchKlinesWithFallback(sym, interval = '1d', limit = 26) {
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

    const periodOpenTime = Number(tick.periodOpenTime);
    const openPrice = parseFloat(tick.openPrice);
    const actualHigh = parseFloat(tick.actualHigh);
    const actualLow = parseFloat(tick.actualLow);
    const currPrice = parseFloat(tick.currPrice);
    if (!Number.isFinite(currPrice) || !Number.isFinite(openPrice) || currPrice <= 0) return;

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
    const isNearPeriodEnd = (now.getUTCHours() === 23 && now.getUTCMinutes() === 59 && now.getUTCSeconds() >= 55);
    const isInGrace = nowMs < graceUntil;
    const settings = Object.assign({}, DEFAULT_SETTINGS, state.settings || {});
    const buyHigherThanSell = vols.buyVol > vols.sellVol;
    w.buyDominant = buyHigherThanSell;

    const belowOpenNow = currPrice < openPrice;
    if (actualLow < openPrice || belowOpenNow) {
        w.dippedBelowOpen = true;
    }

    if (belowOpenNow) {
        w.reclaimConfirmTicks = 0;
        if (!isInGrace) {
            w.liveDippedBelowOpen = true;
            w.armedForReclaim = true;
        }
    } else if (w.armedForReclaim && currPrice >= openPrice && buyHigherThanSell) {
        w.reclaimConfirmTicks = (w.reclaimConfirmTicks || 0) + 1;
    } else if (w.armedForReclaim && currPrice < openPrice) {
        w.reclaimConfirmTicks = 0;
    }

    let changed = false;

    const closeTrade = (t, reason, pnlValue) => {
        t.status = 'CLOSED';
        t.closeReason = reason;
        t.exitPrice = currPrice;
        t.realizedPnl = Number(pnlValue.toFixed(2));
        t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
        w.lastCloseAt = nowMs;
        changed = true;
    };

    state.trades.forEach(t => {
        if (t.symbol === sym && t.status === 'OPEN') {
            const floatingPnl = (currPrice - t.entryPrice) * t.qty;

            if (typeof t.peakPnl !== 'number' || floatingPnl > t.peakPnl) {
                t.peakPnl = floatingPnl;
                changed = true;
            }

            if (floatingPnl >= t.tpUsd) {
                closeTrade(t, 'هدف كامل', cfg.tpUsd);
                w.armedForReclaim = false;
                w.reclaimConfirmTicks = 0;
                return;
            }

            const minTrailPeak = cfg.minTrailPeakUsd || 0;
            if (settings.trailGuard && t.peakPnl >= minTrailPeak && t.peakPnl > 0) {
                const halfTarget = t.peakPnl * 0.5;
                if (floatingPnl <= halfTarget) {
                    closeTrade(t, `حماية 50% (قمة $${t.peakPnl.toFixed(2)} ← حد $${halfTarget.toFixed(2)})`, floatingPnl);
                    w.armedForReclaim = false;
                    w.reclaimConfirmTicks = 0;
                    return;
                }
            }

            if (settings.rebreakGuard && belowOpenNow) {
                closeTrade(t, 'تراجع تحت افتتاح اليوم (حماية)', floatingPnl);
                w.reclaimConfirmTicks = 0;
                w.armedForReclaim = false;
                return;
            }

            if (settings.closeAtHourEnd && isNearPeriodEnd) {
                closeTrade(t, 'نهاية اليوم', floatingPnl);
                w.armedForReclaim = false;
                w.reclaimConfirmTicks = 0;
            }
        }
    });

    const maxTradesCap = cfg.maxTradesPerPeriod || MAX_TRADES_PER_PERIOD;
    const underPeriodTradeCap = (w.cycleCount || 0) < maxTradesCap;
    const isSmallCapEligible = !cfg.maxPriceUsd || currPrice <= cfg.maxPriceUsd;
    const hasOpenTradeForSymbol = state.trades.some(t => t.symbol === sym && t.status === 'OPEN');
    const reclaimedOpenAbove = w.liveDippedBelowOpen && currPrice >= openPrice && buyHigherThanSell && ((w.reclaimConfirmTicks || 0) >= CONFIRM_TICKS_REQUIRED);
    const cooldownPassed = !w.lastCloseAt || ((nowMs - w.lastCloseAt) >= COOLDOWN_MS);
    const canOpenFromReclaim = w.armedForReclaim && reclaimedOpenAbove;

    w.lastTickCheck = {
        time: now.toISOString(),
        timeframe: cfg.timeframe,
        maxPriceUsd: cfg.maxPriceUsd,
        isSmallCapEligible,
        openPrice,
        firstResistance,
        actualLow,
        actualHigh,
        currPrice,
        dippedBelowOpen: w.dippedBelowOpen,
        liveDippedBelowOpen: w.liveDippedBelowOpen,
        armedForReclaim: w.armedForReclaim,
        reclaimConfirmTicks: w.reclaimConfirmTicks,
        cycleCount: w.cycleCount,
        maxTradesCap,
        underPeriodTradeCap,
        cooldownPassed,
        reclaimedOpenAbove,
        isInGrace,
        hasOpenTradeForSymbol
    };

    if (!hasOpenTradeForSymbol && !isInGrace && underPeriodTradeCap && isSmallCapEligible && cooldownPassed && canOpenFromReclaim && currPrice > 0 && !isNearPeriodEnd) {
        w.armedForReclaim = false;
        w.reclaimConfirmTicks = 0;
        w.liveDippedBelowOpen = false;
        w.cycleCount += 1;
        w.lastSkipReason = null;

        const maxSlippage = openPrice * MAX_OPEN_SLIPPAGE_PCT;
        const entryPrice = ((currPrice - openPrice) <= maxSlippage) ? openPrice : currPrice;
        const qty = Number((cfg.notionalUsd / entryPrice).toFixed(4));
        const targetPrice = entryPrice + (cfg.tpUsd / qty);

        state.trades.unshift({
            id: `${sym}_${cfg.timeframe}_${periodOpenTime}_${w.cycleCount}_${Date.now()}`,
            symbol: sym,
            label: cfg.label,
            timeframe: cfg.timeframe,
            side: 'LONG',
            notionalUsd: cfg.notionalUsd,
            qty,
            cycle: w.cycleCount,
            isReentry: false,
            periodOpenTime,
            openPrice,
            firstResistance,
            entryPrice,
            targetPrice,
            tpUsd: cfg.tpUsd,
            minTrailPeakUsd: cfg.minTrailPeakUsd,
            peakPnl: 0,
            status: 'OPEN',
            closeReason: null,
            openedAt: new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' }),
            closedAt: null,
            exitPrice: null,
            realizedPnl: null
        });
        changed = true;
        console.log(`[OPEN:1D:ONCE] ${sym} notional=$${cfg.notionalUsd} tp=$${cfg.tpUsd} trailMin=$${cfg.minTrailPeakUsd} at ${entryPrice}`);
    } else if (!hasOpenTradeForSymbol && currPrice >= openPrice) {
        const reasons = [];
        if (isInGrace) reasons.push('wake_grace');
        if (!underPeriodTradeCap) reasons.push('daily_once_used');
        if (!isSmallCapEligible) reasons.push('price_above_1usd');
        if (!cooldownPassed) reasons.push('cooldown_active');
        if (!w.liveDippedBelowOpen) reasons.push('no_live_dip_below_open');
        if (!w.armedForReclaim) reasons.push('not_armed');
        if (w.armedForReclaim && w.reclaimConfirmTicks < CONFIRM_TICKS_REQUIRED) reasons.push('awaiting_confirm_ticks');
        if (!buyHigherThanSell) reasons.push('bearish_flow');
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
            console.log(`[WS] Connected (1D small-caps <= $1 once/day + aggTrade) to ${baseWs}`);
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
    console.log(`Daily Small-Cap Radar Server (1 trade/day) running on http://localhost:${PORT}`);
    pollAllSymbols(true);
    connectBinanceWebSocket();
    setInterval(() => pollAllSymbols(false), FALLBACK_POLL_MS);
    startKeepAlivePing();
});
