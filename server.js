const http = require('http');
const https = require('https');
const fs = require('fs');
const path = require('path');

const PORT = process.env.PORT || 3000;
const STATE_FILE = path.join(__dirname, 'radar_state.json');
const HTML_FILE = path.join(__dirname, 'index.html');
const POLL_MS = 1000;
const WAKE_GRACE_MS = 20000; // 20 ثانية سماح بعد التشغيل أو الاستيقاظ
const GAP_THRESHOLD_MS = 5000;
const SELF_PING_MS = 10 * 60 * 1000; // نبضة إبقاء حية كل 10 دقائق

const BINANCE_ENDPOINTS = [
    'https://data-api.binance.vision',
    'https://api-gcp.binance.com',
    'https://api1.binance.com',
    'https://api.binance.com'
];

const PAPER_TARGETS = {
    BTCUSDT: { label: 'BTC', qty: 1, tpUsd: 200 },
    ETHUSDT: { label: 'ETH', qty: 1, tpUsd: 10 },
    BNBUSDT: { label: 'BNB', qty: 1, tpUsd: 10 }
};

const DEFAULT_SETTINGS = {
    trailGuard: true,
    rebreakGuard: true,
    closeAtHourEnd: true
};

let lastPollAt = Date.now();
let graceUntil = Date.now() + WAKE_GRACE_MS;

function getUtcDayKey() {
    return new Date().toISOString().slice(0, 10);
}

function createFreshState(settings = DEFAULT_SETTINGS) {
    return {
        dayKey: getUtcDayKey(),
        trades: [],
        settings: Object.assign({}, DEFAULT_SETTINGS, settings),
        prices: { BTCUSDT: null, ETHUSDT: null, BNBUSDT: null },
        watchers: {
            BTCUSDT: { hourOpenTime: null, dippedBelowOpen: false, liveDippedBelowOpen: false, armedForReclaim: false, buyDominant: false, cycleCount: 0, lastSkipReason: null, lastTickCheck: null },
            ETHUSDT: { hourOpenTime: null, dippedBelowOpen: false, liveDippedBelowOpen: false, armedForReclaim: false, buyDominant: false, cycleCount: 0, lastSkipReason: null, lastTickCheck: null },
            BNBUSDT: { hourOpenTime: null, dippedBelowOpen: false, liveDippedBelowOpen: false, armedForReclaim: false, buyDominant: false, cycleCount: 0, lastSkipReason: null, lastTickCheck: null }
        }
    };
}

function loadState() {
    const today = getUtcDayKey();
    try {
        if (fs.existsSync(STATE_FILE)) {
            const raw = JSON.parse(fs.readFileSync(STATE_FILE, 'utf8'));
            if (raw && raw.dayKey === today && Array.isArray(raw.trades)) {
                return Object.assign(createFreshState(raw.settings), raw, {
                    dayKey: today,
                    settings: Object.assign({}, DEFAULT_SETTINGS, raw.settings || {}),
                    prices: Object.assign({ BTCUSDT: null, ETHUSDT: null, BNBUSDT: null }, raw.prices || {}),
                    watchers: Object.assign(createFreshState().watchers, raw.watchers || {})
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

function calcCandleVolumesV5(c) {
    const totalVol = Number(c[5]);
    const high = Number(c[2]);
    const low = Number(c[3]);
    const close = Number(c[4]);
    const range = high - low;
    const ratio = range === 0 ? 0.5 : (close - low) / range;
    const buyVol = totalVol * ratio;
    const sellVol = totalVol - buyVol;
    return { totalVol, buyVol, sellVol };
}

function processSymbolTick(sym, currKline) {
    ensureDay();
    const cfg = PAPER_TARGETS[sym];
    if (!cfg || !Array.isArray(currKline) || currKline.length < 6) return;

    const hourOpenTime = Number(currKline[0]);
    const openPrice = parseFloat(currKline[1]);
    const actualHigh = parseFloat(currKline[2]);
    const actualLow = parseFloat(currKline[3]);
    const currPrice = parseFloat(currKline[4]);
    const vols = calcCandleVolumesV5(currKline);

    state.prices[sym] = currPrice;

    if (!state.watchers[sym]) {
        state.watchers[sym] = {
            hourOpenTime: null,
            dippedBelowOpen: false,
            liveDippedBelowOpen: false,
            armedForReclaim: false,
            buyDominant: false,
            cycleCount: 0,
            lastSkipReason: null,
            lastTickCheck: null
        };
    }
    const watcher = state.watchers[sym];

    if (watcher.hourOpenTime !== hourOpenTime) {
        watcher.hourOpenTime = hourOpenTime;
        watcher.dippedBelowOpen = false;
        watcher.liveDippedBelowOpen = false;
        watcher.armedForReclaim = false;
        watcher.cycleCount = 0;
        watcher.lastSkipReason = null;
    }

    const nowMs = Date.now();
    const now = new Date(nowMs);
    const isNearHourEnd = now.getUTCMinutes() === 59 && now.getUTCSeconds() >= 55;
    const isInGrace = nowMs < graceUntil;
    const settings = Object.assign({}, DEFAULT_SETTINGS, state.settings || {});
    const buyHigherThanSell = vols.buyVol > vols.sellVol;
    watcher.buyDominant = buyHigherThanSell;

    const belowOpenNow = currPrice < openPrice;
    if (actualLow < openPrice || belowOpenNow) {
        watcher.dippedBelowOpen = true;
    }

    // لا نُسلّح صفقة جديدة إلا بعد نزول فعلي تحت الافتتاح أثناء المراقبة الحية بعد انتهاء فترة السماح
    if (!isInGrace && belowOpenNow) {
        watcher.liveDippedBelowOpen = true;
        watcher.armedForReclaim = true;
    }

    let changed = false;

    state.trades.forEach(t => {
        if (t.symbol === sym && t.status === 'OPEN') {
            const peakPrice = Math.max(currPrice, actualHigh);
            const floatingPnl = (currPrice - t.entryPrice) * t.qty;
            const maxFloatingPnl = (peakPrice - t.entryPrice) * t.qty;

            if (typeof t.peakPnl !== 'number' || maxFloatingPnl > t.peakPnl) {
                t.peakPnl = maxFloatingPnl;
                changed = true;
            }

            // 1) إغلاق فوري عند تحقيق الهدف الكامل ($200 لـ BTC أو $10 لـ ETH/BNB) على مدار الساعة
            if (maxFloatingPnl >= t.tpUsd || floatingPnl >= t.tpUsd) {
                t.status = 'CLOSED';
                t.closeReason = 'هدف كامل';
                t.exitPrice = peakPrice >= t.targetPrice ? t.targetPrice : currPrice;
                t.realizedPnl = cfg.tpUsd;
                t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                watcher.armedForReclaim = false;
                changed = true;
                return;
            }

            // 2) حماية الربح: إذا تراجع الربح إلى 50% من أعلى قمة وصلتها الصفقة
            if (settings.trailGuard && t.peakPnl > 0 && floatingPnl > 0) {
                const halfPeakFloor = t.peakPnl * 0.5;
                if (floatingPnl <= halfPeakFloor) {
                    t.status = 'CLOSED';
                    t.closeReason = 'حماية ربح (50% من القمة)';
                    t.exitPrice = currPrice;
                    t.realizedPnl = Number(floatingPnl.toFixed(2));
                    t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                    watcher.armedForReclaim = false;
                    changed = true;
                    return;
                }
            }

            // 3) حماية عند التراجع تحت افتتاح الساعة + تجهيز لإعادة الدخول عند الاختراق القادم
            if (settings.rebreakGuard && belowOpenNow) {
                t.status = 'CLOSED';
                t.closeReason = 'تراجع تحت الافتتاح (حماية)';
                t.exitPrice = currPrice;
                t.realizedPnl = Number(floatingPnl.toFixed(2));
                t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                watcher.liveDippedBelowOpen = !isInGrace;
                watcher.armedForReclaim = !isInGrace;
                changed = true;
                return;
            }

            // 4) إغلاق نهاية الساعة إذا كان مفعلاً
            if (settings.closeAtHourEnd && isNearHourEnd) {
                t.status = 'CLOSED';
                t.closeReason = 'نهاية الساعة';
                t.exitPrice = currPrice;
                t.realizedPnl = Number(floatingPnl.toFixed(2));
                t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
                watcher.armedForReclaim = false;
                changed = true;
            }
        }
    });

    const hasOpenTradeForSymbol = state.trades.some(t => t.symbol === sym && t.status === 'OPEN');
    const reclaimedOpenAbove = watcher.liveDippedBelowOpen && currPrice > openPrice;

    watcher.lastTickCheck = {
        time: now.toISOString(),
        openPrice,
        actualLow,
        actualHigh,
        currPrice,
        dippedBelowOpen: watcher.dippedBelowOpen,
        liveDippedBelowOpen: watcher.liveDippedBelowOpen,
        armedForReclaim: watcher.armedForReclaim,
        reclaimedOpenAbove,
        isInGrace,
        hasOpenTradeForSymbol
    };

    if (!hasOpenTradeForSymbol && !isInGrace && watcher.armedForReclaim && reclaimedOpenAbove && currPrice > 0 && !isNearHourEnd) {
        watcher.armedForReclaim = false;
        watcher.liveDippedBelowOpen = false;
        watcher.cycleCount += 1;
        watcher.lastSkipReason = null;
        const entryPrice = currPrice;
        const targetPrice = entryPrice + (cfg.tpUsd / cfg.qty);
        state.trades.unshift({
            id: `${sym}_${hourOpenTime}_${watcher.cycleCount}_${Date.now()}`,
            symbol: sym,
            label: cfg.label,
            side: 'BUY',
            qty: cfg.qty,
            cycle: watcher.cycleCount,
            hourOpenTime,
            openPrice,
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
        console.log(`[OPEN] ${sym} cycle #${watcher.cycleCount} at ${entryPrice} (open: ${openPrice}, buy>sell: ${buyHigherThanSell})`);
    } else if (!hasOpenTradeForSymbol && currPrice > openPrice) {
        const reasons = [];
        if (isInGrace) reasons.push('wake_grace');
        if (!watcher.liveDippedBelowOpen) reasons.push('no_live_dip_below_open');
        if (!watcher.armedForReclaim) reasons.push('not_armed');
        if (isNearHourEnd) reasons.push('near_hour_end');
        if (reasons.length) watcher.lastSkipReason = reasons.join(',');
    }

    if (changed) {
        saveState(state);
    }
}

async function fetchKlinesWithFallback(sym) {
    for (const baseUrl of BINANCE_ENDPOINTS) {
        try {
            const resp = await fetch(`${baseUrl}/api/v3/klines?symbol=${sym}&interval=1h&limit=2`);
            if (resp.status === 451 || resp.status === 403) {
                continue;
            }
            if (!resp.ok) {
                console.error(`Binance HTTP ${resp.status} from ${baseUrl} for ${sym}`);
                continue;
            }
            const data = await resp.json();
            if (Array.isArray(data) && data.length > 0) {
                return data;
            }
        } catch (err) {
            // جرب النقطة البديلة التالية
        }
    }
    console.error(`All Binance endpoints failed or returned 451 for ${sym}`);
    return null;
}

let isPolling = false;
async function pollAllSymbols() {
    if (isPolling) return;
    isPolling = true;
    try {
        const nowMs = Date.now();
        if ((nowMs - lastPollAt) > GAP_THRESHOLD_MS) {
            graceUntil = nowMs + WAKE_GRACE_MS;
            Object.keys(state.watchers || {}).forEach(sym => {
                if (state.watchers[sym]) {
                    state.watchers[sym].liveDippedBelowOpen = false;
                    state.watchers[sym].armedForReclaim = false;
                }
            });
        }
        lastPollAt = nowMs;

        const syms = Object.keys(PAPER_TARGETS);
        await Promise.all(syms.map(async (sym) => {
            const data = await fetchKlinesWithFallback(sym);
            if (data) {
                processSymbolTick(sym, data[data.length - 1]);
            }
        }));
    } catch (err) {
        console.error('Binance poll error:', err.message);
    } finally {
        isPolling = false;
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
    pollAllSymbols();
    setInterval(pollAllSymbols, POLL_MS);
    startKeepAlivePing();
});
