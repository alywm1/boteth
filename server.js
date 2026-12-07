const http = require('http');
const https = require('https');
const fs = require('fs');
const path = require('path');

const PORT = process.env.PORT || 3000;
const STATE_FILE = path.join(__dirname, 'radar_state.json');
const HTML_FILE = path.join(__dirname, 'index.html');
const FALLBACK_POLL_MS = 2500;
const UNIVERSE_REFRESH_MS = 15 * 60 * 1000;
const UNIVERSE_RETRY_MS = 15 * 1000;
const ENDPOINT_COOLDOWN_MS = 60 * 1000;
const POLL_STEP_DELAY_MS = 120;
const HOURLY_CACHE_TTL_MS = 120 * 1000;
const WAKE_GRACE_MS = 20000;
const GAP_THRESHOLD_MS = 15000;
const SELF_PING_MS = 10 * 60 * 1000;
const WS_RECONNECT_MS = 3000;
const MAX_OPEN_SLIPPAGE_PCT = 0.0005;
const COOLDOWN_MS = 60000;
const CONFIRM_TICKS_REQUIRED = 2;
const ENTRY_CONFIRM_DELAY_MS = 60 * 1000;
const NEAR_OPEN_PROXIMITY_PCT = 0.35;
const ALLOW_BREAKOUT_WITH_SELL_DOMINANCE = true;
const ALLOW_BREAKOUT_WITHOUT_BUY_DOMINANCE = true;
const ALLOW_BREAKOUT_WITHOUT_OPEN_DIP = true;
const BUY_DOMINANCE_MIN_RATIO = 1.10;
const DAY_BUY_DOMINANCE_MIN_RATIO = 1.10;
const FEE_RATE_PCT = 0.1;
const MAX_SYMBOL_PRICE_USD = 1.0;
const MAX_UNIVERSE_COINS = 300;
const MAX_DAILY_TRADES = 10;
const MAX_TRADES_PER_SYMBOL_DAILY = 1;
const FAR_SELL_LIQUIDITY_MIN_PCT = 1.5;
const NOTIONAL_USD = 1000;
const TP_TARGET_USD = 30;
const PROTECT_ARM_USD = 10;
const PROTECT_FLOOR_USD = 10;
const STRONG_PUMP_PCT = 3.5;
const MAX_ACTIVITY_LOGS = 200;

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

const EXCLUDED_SUFFIXES = ['UPUSDT', 'DOWNUSDT', 'BULLUSDT', 'BEARUSDT'];

let SYMBOLS = [];
let PAPER_TARGETS = {};

const DEFAULT_SETTINGS = {
    trailGuard: false,
    rebreakGuard: false,
    closeAtHourEnd: false,
    closeAtFirstRes: false
};

let lastPollAt = Date.now();
let lastUniverseRefreshAt = 0;
let lastUniverseFailAt = 0;
let lastAltMarketSyncAt = 0;
let graceUntil = Date.now() + WAKE_GRACE_MS;
let ws = null;
let wsEndpointIndex = 0;
let wsReconnectTimer = null;
let lastWsMessageAt = 0;

const endpointCooldownUntil = new Map();
const symbolAnalysisCache = {};
const latestPeriodCandle = {};
const latestClosed15m = {};
const hourlyMomentumCache = {};

function logInfo(tag, message) {
    console.log(`[${new Date().toISOString()}] [${tag}] ${message}`);
}

function areAllBinanceEndpointsCoolingDown(nowMs = Date.now()) {
    return BINANCE_ENDPOINTS.every(url => (endpointCooldownUntil.get(url) || 0) > nowMs);
}

function buildTargetsFromSymbols(symbolList) {
    const map = {};
    symbolList.forEach(sym => {
        map[sym] = {
            label: sym.replace(/USDT$/, ''),
            timeframe: '1d',
            notionalUsd: NOTIONAL_USD,
            tpUsd: TP_TARGET_USD,
            protectArmUsd: PROTECT_ARM_USD,
            protectFloorUsd: PROTECT_FLOOR_USD,
            maxPriceUsd: MAX_SYMBOL_PRICE_USD
        };
    });
    return map;
}

function createFreshWatcher() {
    return {
        timeframe: null,
        periodOpenTime: null,
        dippedBelowOpen: false,
        liveDippedBelowOpen: false,
        nearOpenArmed: false,
        armedForReclaim: false,
        reclaimConfirmTicks: 0,
        pending15mCandleOpenTime: null,
        confirmStartAt: null,
        awaitingConfirmation: false,
        buyDominant: false,
        buyRatio: 0,
        aboveHourOpen: false,
        isFastCoin: false,
        farSellLiquidity: false,
        sellDistPct: null,
        closed15mAboveOpen: false,
        hadStrongPumpToday: false,
        pumpedAndBrokenToday: false,
        validRsiEntry: false,
        weakExhaustedRebound: false,
        currentRsi: null,
        rsiReason: null,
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

function sanitizeSettings(rawSettings = {}) {
    return Object.assign({}, DEFAULT_SETTINGS, rawSettings, {
        trailGuard: false,
        rebreakGuard: false
    });
}

function createFreshState(settings = DEFAULT_SETTINGS) {
    return {
        dayKey: getUtcDayKey(),
        trades: [],
        activityLogs: [],
        settings: sanitizeSettings(settings),
        prices: buildEmptyMap(),
        resistances: buildEmptyMap(),
        watchers: buildEmptyWatchers()
    };
}

function saveState(stateObj) {
    try {
        fs.writeFileSync(STATE_FILE, JSON.stringify(stateObj, null, 2), 'utf8');
    } catch (err) {
        console.error('Error saving radar_state.json:', err.message);
    }
}

function loadState() {
    const today = getUtcDayKey();
    try {
        if (fs.existsSync(STATE_FILE)) {
            const raw = JSON.parse(fs.readFileSync(STATE_FILE, 'utf8'));
            if (raw && raw.dayKey === today && Array.isArray(raw.trades)) {
                const mergedWatchers = buildEmptyWatchers();
                if (raw.watchers && typeof raw.watchers === 'object') {
                    Object.keys(raw.watchers).forEach(s => {
                        mergedWatchers[s] = Object.assign({}, createFreshWatcher(), raw.watchers[s] || {});
                    });
                }
                const filteredTrades = raw.trades.slice(0, MAX_DAILY_TRADES);
                const mergedSettings = sanitizeSettings(raw.settings || {});
                logInfo('STATE', `Loaded ${filteredTrades.length} trades for ${today}`);
                return Object.assign(createFreshState(mergedSettings), raw, {
                    dayKey: today,
                    trades: filteredTrades,
                    activityLogs: Array.isArray(raw.activityLogs) ? raw.activityLogs.slice(0, MAX_ACTIVITY_LOGS) : [],
                    settings: mergedSettings,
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
    logInfo('STATE', `Created fresh state for ${today}`);
    return fresh;
}

let state = loadState();

function initSymbolStructures(symbolList) {
    symbolList.forEach(s => {
        if (!symbolAnalysisCache[s]) {
            symbolAnalysisCache[s] = {
                periodOpenTime: null,
                firstRes: null,
                isFastCoin: false,
                resistancesList: []
            };
        }
        if (!(s in latestPeriodCandle)) latestPeriodCandle[s] = null;
        if (!(s in latestClosed15m)) latestClosed15m[s] = null;
        if (!hourlyMomentumCache[s]) {
            hourlyMomentumCache[s] = {
                updatedAt: 0,
                validRsiEntry: false,
                weakExhaustedRebound: false,
                currentRsi: null,
                hourOpenPrice: null,
                aboveHourOpen: false,
                reason: 'بانتظار فحص شمعة الساعة و RSI'
            };
        }
        if (state && state.watchers && !state.watchers[s]) {
            state.watchers[s] = createFreshWatcher();
        }
        if (state && state.prices && !(s in state.prices)) state.prices[s] = null;
        if (state && state.resistances && !(s in state.resistances)) state.resistances[s] = null;
    });
}

function ensureDay() {
    const today = getUtcDayKey();
    if (state.dayKey !== today) {
        state = createFreshState(state.settings);
        initSymbolStructures(SYMBOLS);
        saveState(state);
        logInfo('DAY', `Rolled over to new UTC day: ${today}`);
    }
}

function recordActivityLog(stateObj, type, symbol, reason, extra = {}) {
    if (!stateObj) return;
    if (!Array.isArray(stateObj.activityLogs)) {
        stateObj.activityLogs = [];
    }
    const nowMs = Date.now();
    const entry = {
        id: `${nowMs}_${Math.random().toString(36).slice(2, 7)}`,
        time: new Date(nowMs).toISOString(),
        timeAr: new Date(nowMs).toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit', second: '2-digit' }),
        type,
        symbol,
        reason,
        ...extra
    };

    const prevTop = stateObj.activityLogs[0];
    if (
        prevTop &&
        prevTop.type === entry.type &&
        prevTop.symbol === entry.symbol &&
        extra.tradeId &&
        prevTop.tradeId === extra.tradeId
    ) {
        return;
    }

    stateObj.activityLogs.unshift(entry);
    if (stateObj.activityLogs.length > MAX_ACTIVITY_LOGS) {
        stateObj.activityLogs = stateObj.activityLogs.slice(0, MAX_ACTIVITY_LOGS);
    }
    saveState(stateObj);
    logInfo(type, `${symbol}: ${reason}`);
}

function calcNetPnlAfterFees(entryPrice, exitPrice, qty, notionalUsd = NOTIONAL_USD, feeRatePct = FEE_RATE_PCT) {
    const ep = Number(entryPrice);
    const xp = Number(exitPrice);
    const q = Number(qty);
    const grossPnl = (Number.isFinite(ep) && Number.isFinite(xp) && Number.isFinite(q)) ? ((xp - ep) * q) : 0;
    const entryNotional = (Number.isFinite(ep) && Number.isFinite(q) && ep > 0 && q > 0) ? (ep * q) : notionalUsd;
    const exitNotional = (Number.isFinite(xp) && Number.isFinite(q) && xp > 0 && q > 0) ? (xp * q) : notionalUsd;
    const totalFees = (entryNotional * (feeRatePct / 100)) + (exitNotional * (feeRatePct / 100));
    const netPnl = grossPnl - totalFees;
    return {
        grossPnl: Number(grossPnl.toFixed(2)),
        totalFees: Number(totalFees.toFixed(2)),
        netPnl: Number(netPnl.toFixed(2))
    };
}

function computeTrailingFloorFromPeak(peakNetPnl, armUsd = PROTECT_ARM_USD, baseFloorUsd = PROTECT_FLOOR_USD) {
    const peak = Number(peakNetPnl);
    const arm = Math.max(10, Number(armUsd) || PROTECT_ARM_USD);
    const baseFloor = Math.max(10, Number(baseFloorUsd) || PROTECT_FLOOR_USD);
    if (!Number.isFinite(peak) || peak < arm) {
        return null;
    }
    if (peak >= 28) {
        return Math.max(baseFloor, Number((peak - 8).toFixed(2)));
    }
    if (peak >= 24) {
        return Math.max(baseFloor, Number((peak - 6).toFixed(2)));
    }
    if (peak >= 19) {
        return Math.max(baseFloor, Number((peak - 4).toFixed(2)));
    }
    if (peak >= 14) {
        return Math.max(baseFloor, Number((peak - 3).toFixed(2)));
    }
    return baseFloor;
}

function updateTradeTrailingState(trade, currentNetPnl) {
    const armUsd = Math.max(10, Number(trade.protectArmUsd || PROTECT_ARM_USD));
    const baseFloorUsd = Math.max(10, Number(trade.protectFloorUsd || PROTECT_FLOOR_USD));
    let changed = false;

    const prevPeak = Number.isFinite(Number(trade.peakPnl)) ? Number(trade.peakPnl) : 0;
    const netNow = Number.isFinite(Number(currentNetPnl)) ? Number(currentNetPnl) : prevPeak;
    const nextPeak = Number(Math.max(prevPeak, netNow).toFixed(2));
    if (nextPeak > prevPeak) {
        trade.peakPnl = nextPeak;
        changed = true;
    }

    if (trade.peakPnl >= armUsd) {
        if (!trade.protectedArmed) {
            trade.protectedArmed = true;
            changed = true;
        }
        const computedFloor = computeTrailingFloorFromPeak(trade.peakPnl, armUsd, baseFloorUsd);
        const prevFloor = Number.isFinite(Number(trade.trailingFloorUsd)) ? Number(trade.trailingFloorUsd) : baseFloorUsd;
        const nextFloor = computedFloor !== null ? Math.max(prevFloor, computedFloor) : prevFloor;
        if (!Number.isFinite(Number(trade.trailingFloorUsd)) || nextFloor > prevFloor) {
            trade.trailingFloorUsd = Number(nextFloor.toFixed(2));
            changed = true;
        }
    }

    return changed;
}

function mergeSingleTradePair(cur, inc) {
    if (!cur) return inc;
    if (!inc) return cur;
    if (cur.status === 'CLOSED') return cur;
    if (inc.status === 'CLOSED') return inc;

    const merged = Object.assign({}, inc, cur);
    const curPeak = Number(cur.peakPnl) || 0;
    const incPeak = Number(inc.peakPnl) || 0;
    merged.peakPnl = Number(Math.max(curPeak, incPeak).toFixed(2));

    const curFloor = Number.isFinite(Number(cur.trailingFloorUsd)) ? Number(cur.trailingFloorUsd) : -Infinity;
    const incFloor = Number.isFinite(Number(inc.trailingFloorUsd)) ? Number(inc.trailingFloorUsd) : -Infinity;
    if (Number.isFinite(Math.max(curFloor, incFloor))) {
        merged.trailingFloorUsd = Number(Math.max(curFloor, incFloor).toFixed(2));
    }
    merged.protectedArmed = Boolean(cur.protectedArmed || inc.protectedArmed || merged.peakPnl >= (merged.protectArmUsd || PROTECT_ARM_USD));
    if (Number.isFinite(Number(inc.floatingNetPnl))) {
        merged.floatingNetPnl = Number(inc.floatingNetPnl);
    }
    return merged;
}

function mergeIncomingTradesSafely(existingTrades, incomingTrades) {
    if (!Array.isArray(incomingTrades) || !incomingTrades.length) {
        return Array.isArray(existingTrades) ? existingTrades.slice(0, MAX_DAILY_TRADES) : [];
    }
    const byId = new Map();

    (existingTrades || []).forEach(t => {
        if (t && t.id) byId.set(t.id, t);
    });

    incomingTrades.forEach(inc => {
        if (!inc || !inc.id) return;
        const cur = byId.get(inc.id);
        byId.set(inc.id, mergeSingleTradePair(cur, inc));
    });

    return Array.from(byId.values())
        .sort((a, b) => {
            const ta = Number(String(a.id || '').split('_').pop()) || 0;
            const tb = Number(String(b.id || '').split('_').pop()) || 0;
            return tb - ta;
        })
        .slice(0, MAX_DAILY_TRADES);
}

function closeTradeByIdManual(tradeId) {
    ensureDay();
    let closedTrade = null;
    state.trades.forEach(t => {
        if (t && t.id === tradeId && t.status === 'OPEN') {
            const livePrice = Number(state.prices[t.symbol]) || Number(t.entryPrice);
            const pnlCalc = calcNetPnlAfterFees(t.entryPrice, livePrice, t.qty, t.notionalUsd || NOTIONAL_USD, t.feeRatePct || FEE_RATE_PCT);
            updateTradeTrailingState(t, pnlCalc.netPnl);
            t.status = 'CLOSED';
            t.closeReason = 'إغلاق يدوي';
            t.exitPrice = livePrice;
            t.grossPnl = pnlCalc.grossPnl;
            t.feesPaid = pnlCalc.totalFees;
            t.realizedPnl = pnlCalc.netPnl;
            t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
            if (state.watchers[t.symbol]) {
                state.watchers[t.symbol].lastCloseAt = Date.now();
                state.watchers[t.symbol].awaitingConfirmation = false;
                state.watchers[t.symbol].confirmStartAt = null;
                state.watchers[t.symbol].pending15mCandleOpenTime = null;
            }
            recordActivityLog(state, 'CLOSE', t.symbol, 'إغلاق يدوي', {
                tradeId: t.id,
                netPnl: pnlCalc.netPnl,
                feesPaid: pnlCalc.totalFees,
                exitPrice: livePrice,
                peakNetPnl: t.peakPnl || 0,
                trailingFloorUsd: t.trailingFloorUsd ?? null
            });
            closedTrade = t;
        }
    });
    if (closedTrade) {
        saveState(state);
    }
    return closedTrade;
}

function evaluateOpenTradesForPrice(sym, currPrice, nowMs = Date.now()) {
    if (!Number.isFinite(Number(currPrice)) || Number(currPrice) <= 0) return false;
    const price = Number(currPrice);
    const now = new Date(nowMs);
    const isNearPeriodEnd = (now.getUTCHours() === 23 && now.getUTCMinutes() === 59 && now.getUTCSeconds() >= 55);
    const settings = sanitizeSettings(state.settings || {});
    const w = state.watchers[sym];
    let changed = false;

    const closeTrade = (t, reason, netPnlValue, grossPnlValue, feesValue) => {
        t.status = 'CLOSED';
        t.closeReason = reason;
        t.exitPrice = price;
        t.grossPnl = Number(grossPnlValue.toFixed(2));
        t.feesPaid = Number(feesValue.toFixed(2));
        t.realizedPnl = Number(netPnlValue.toFixed(2));
        t.closedAt = new Date(nowMs).toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
        if (w) {
            w.lastCloseAt = nowMs;
            w.awaitingConfirmation = false;
            w.confirmStartAt = null;
            w.pending15mCandleOpenTime = null;
            if (reason.includes('حماية') || reason.includes('30')) {
                w.pumpedAndBrokenToday = true;
                w.armedForReclaim = false;
                w.reclaimConfirmTicks = 0;
            }
        }
        recordActivityLog(state, 'CLOSE', t.symbol, reason, {
            tradeId: t.id,
            netPnl: t.realizedPnl,
            feesPaid: t.feesPaid,
            exitPrice: price,
            peakNetPnl: Number(t.peakPnl || 0),
            trailingFloorUsd: t.trailingFloorUsd ?? null
        });
        changed = true;
    };

    state.trades.forEach(t => {
        if (t && t.symbol === sym && t.status === 'OPEN') {
            const tpTarget = Number(t.tpUsd || TP_TARGET_USD);
            const baseFloorUsd = Number(t.protectFloorUsd || PROTECT_FLOOR_USD);
            const feeRate = Number(t.feeRatePct || FEE_RATE_PCT);
            const pnlCalc = calcNetPnlAfterFees(t.entryPrice, price, t.qty, t.notionalUsd || NOTIONAL_USD, feeRate);
            const netPnl = pnlCalc.netPnl;

            t.floatingNetPnl = netPnl;
            t.estimatedFees = pnlCalc.totalFees;

            if (updateTradeTrailingState(t, netPnl)) {
                changed = true;
            }

            if (netPnl >= tpTarget) {
                closeTrade(
                    t,
                    `إغلاق نهائي عند صافي ربح $${tpTarget} بعد الرسوم (قمة $${t.peakPnl || netPnl} • حد الحماية $${t.trailingFloorUsd ?? baseFloorUsd})`,
                    netPnl,
                    pnlCalc.grossPnl,
                    pnlCalc.totalFees
                );
                return;
            }

            if (t.protectedArmed && Number.isFinite(Number(t.trailingFloorUsd)) && netPnl <= Number(t.trailingFloorUsd)) {
                closeTrade(
                    t,
                    `حماية أرباح متحركة (قمة $${t.peakPnl} • حد الحماية $${t.trailingFloorUsd} • صافي $${netPnl})`,
                    netPnl,
                    pnlCalc.grossPnl,
                    pnlCalc.totalFees
                );
                return;
            }

            if (settings.closeAtHourEnd && isNearPeriodEnd) {
                closeTrade(
                    t,
                    `نهاية اليوم (قمة $${t.peakPnl || 0} • حد الحماية ${t.trailingFloorUsd != null ? '$' + t.trailingFloorUsd : 'غير مفعل'} • صافي $${netPnl})`,
                    netPnl,
                    pnlCalc.grossPnl,
                    pnlCalc.totalFees
                );
            }
        }
    });

    return changed;
}

async function fetchJsonWithFallback(endpointPath, timeoutMs = 4500) {
    const nowMs = Date.now();
    for (const baseUrl of BINANCE_ENDPOINTS) {
        const blockedUntil = endpointCooldownUntil.get(baseUrl) || 0;
        if (nowMs < blockedUntil) {
            continue;
        }
        try {
            const controller = new AbortController();
            const timer = setTimeout(() => controller.abort(), timeoutMs);
            let resp;
            try {
                resp = await fetch(`${baseUrl}${endpointPath}`, {
                    signal: controller.signal,
                    headers: {
                        'Accept': 'application/json',
                        'User-Agent': 'Mozilla/5.0'
                    }
                });
            } finally {
                clearTimeout(timer);
            }
            if (resp.status === 418 || resp.status === 429) {
                const until = Date.now() + ENDPOINT_COOLDOWN_MS;
                endpointCooldownUntil.set(baseUrl, until);
                logInfo('FETCH', `${baseUrl} -> HTTP ${resp.status} (cooldown ${ENDPOINT_COOLDOWN_MS / 1000}s)`);
                continue;
            }
            if (!resp.ok) {
                if (resp.status !== 451 && resp.status !== 403) {
                    logInfo('FETCH', `${baseUrl}${endpointPath} -> HTTP ${resp.status}`);
                }
                continue;
            }
            return await resp.json();
        } catch (err) {
            // جرب النقطة البديلة التالية
        }
    }
    return null;
}

async function fetchCoinsFromCoinGeckoFallback() {
    const collected = [];
    for (const page of [1, 2]) {
        const url = `https://api.coingecko.com/api/v3/coins/markets?vs_currency=usd&order=volume_desc&per_page=250&page=${page}&sparkline=false`;
        try {
            const controller = new AbortController();
            const timer = setTimeout(() => controller.abort(), 7000);
            let resp;
            try {
                resp = await fetch(url, {
                    signal: controller.signal,
                    headers: {
                        'Accept': 'application/json',
                        'User-Agent': 'Mozilla/5.0'
                    }
                });
            } finally {
                clearTimeout(timer);
            }
            if (!resp.ok) {
                logInfo('FETCH', `CoinGecko page ${page} -> HTTP ${resp.status}`);
                continue;
            }
            const rows = await resp.json();
            if (Array.isArray(rows)) {
                collected.push(...rows);
            }
        } catch (err) {
            logInfo('FETCH', `CoinGecko page ${page} -> ${err.message}`);
        }
    }

    const seen = new Set();
    const list = [];
    for (const row of collected) {
        const rawSym = String(row.symbol || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
        if (!rawSym) continue;
        const sym = rawSym.endsWith('USDT') ? rawSym : `${rawSym}USDT`;
        if (EXCLUDED_SUFFIXES.some(sfx => sym.endsWith(sfx))) continue;
        const price = Number(row.current_price);
        const vol = Number(row.total_volume);
        if (!Number.isFinite(price) || price <= 0 || price > MAX_SYMBOL_PRICE_USD) continue;
        if (!Number.isFinite(vol) || vol <= 0) continue;
        if (seen.has(sym)) continue;
        seen.add(sym);
        list.push(sym);
        if (list.length >= MAX_UNIVERSE_COINS) break;
    }
    return list;
}

async function syncPricesFromBybitFallback() {
    const nowMs = Date.now();
    if ((nowMs - lastAltMarketSyncAt) < 10000) return false;
    lastAltMarketSyncAt = nowMs;

    try {
        const controller = new AbortController();
        const timer = setTimeout(() => controller.abort(), 7000);
        let resp;
        try {
            resp = await fetch('https://api.bybit.com/v5/market/tickers?category=spot', {
                signal: controller.signal,
                headers: { 'Accept': 'application/json', 'User-Agent': 'Mozilla/5.0' }
            });
        } finally {
            clearTimeout(timer);
        }
        if (!resp.ok) return false;
        const json = await resp.json();
        const rows = json?.result?.list;
        if (!Array.isArray(rows) || !rows.length) return false;

        const priceMap = new Map();
        rows.forEach(r => {
            const sym = String(r.symbol || '').toUpperCase();
            const p = parseFloat(r.lastPrice);
            if (sym.endsWith('USDT') && Number.isFinite(p) && p > 0) {
                priceMap.set(sym, p);
            }
        });

        const utcMidnight = new Date();
        utcMidnight.setUTCHours(0, 0, 0, 0);
        const periodOpenTime = utcMidnight.getTime();

        let updatedCount = 0;
        SYMBOLS.forEach(sym => {
            const currPrice = priceMap.get(sym);
            if (!Number.isFinite(currPrice) || currPrice <= 0) return;
            const prevCandle = latestPeriodCandle[sym];
            const openPrice = prevCandle && prevCandle.periodOpenTime === periodOpenTime
                ? prevCandle.openPrice
                : currPrice;
            const highPrice = prevCandle && prevCandle.periodOpenTime === periodOpenTime
                ? Math.max(prevCandle.actualHigh, currPrice)
                : currPrice;
            const lowPrice = prevCandle && prevCandle.periodOpenTime === periodOpenTime
                ? Math.min(prevCandle.actualLow, currPrice)
                : currPrice;

            const tickObj = {
                periodOpenTime,
                openPrice,
                actualHigh: highPrice,
                actualLow: lowPrice,
                currPrice,
                totalVol: prevCandle ? prevCandle.totalVol : 0,
                takerBuyVol: prevCandle ? prevCandle.takerBuyVol : 0
            };
            latestPeriodCandle[sym] = tickObj;
            processSymbolTickData(sym, tickObj);
            updatedCount++;
        });

        if (updatedCount > 0) {
            logInfo('ALT_FEED', `Updated ${updatedCount} symbol prices via Bybit fallback`);
            return true;
        }
    } catch (err) {
        // تجاهل خطأ البديل المؤقت
    }
    return false;
}

async function refresh300CoinUniverse(force = false) {
    const nowMs = Date.now();
    if (!force && SYMBOLS.length >= MAX_UNIVERSE_COINS && (nowMs - lastUniverseRefreshAt) < UNIVERSE_REFRESH_MS) {
        return;
    }
    if (!force && SYMBOLS.length === 0 && (nowMs - lastUniverseFailAt) < UNIVERSE_RETRY_MS) {
        return;
    }

    let candidates = [];
    let sourceLabel = 'Binance';

    if (!areAllBinanceEndpointsCoolingDown(nowMs)) {
        const tickers = await fetchJsonWithFallback('/api/v3/ticker/24hr', 5000);
        if (Array.isArray(tickers) && tickers.length) {
            candidates = tickers
                .filter(t => {
                    const sym = String(t.symbol || '').toUpperCase();
                    if (!sym.endsWith('USDT')) return false;
                    if (EXCLUDED_SUFFIXES.some(sfx => sym.endsWith(sfx))) return false;
                    const lastPrice = parseFloat(t.lastPrice);
                    if (!Number.isFinite(lastPrice) || lastPrice <= 0 || lastPrice > MAX_SYMBOL_PRICE_USD) return false;
                    const quoteVol = parseFloat(t.quoteVolume);
                    return Number.isFinite(quoteVol) && quoteVol > 0;
                })
                .sort((a, b) => parseFloat(b.quoteVolume) - parseFloat(a.quoteVolume))
                .slice(0, MAX_UNIVERSE_COINS)
                .map(t => String(t.symbol).toUpperCase());
        }
    }

    if (!candidates.length) {
        sourceLabel = 'CoinGecko fallback';
        candidates = await fetchCoinsFromCoinGeckoFallback();
    }

    if (candidates.length > 0) {
        const previousSet = new Set(SYMBOLS);
        SYMBOLS = candidates;
        PAPER_TARGETS = buildTargetsFromSymbols(SYMBOLS);
        initSymbolStructures(SYMBOLS);
        lastUniverseRefreshAt = nowMs;
        lastUniverseFailAt = 0;

        const changedList = SYMBOLS.some(s => !previousSet.has(s)) || SYMBOLS.length !== previousSet.size;
        logInfo('UNIVERSE', `Loaded ${SYMBOLS.length} coins <= $${MAX_SYMBOL_PRICE_USD} via ${sourceLabel} (changed=${changedList})`);
        if (changedList && !areAllBinanceEndpointsCoolingDown(Date.now())) {
            connectBinanceWebSocket();
        }
        return;
    }

    lastUniverseFailAt = nowMs;
    logInfo('UNIVERSE', 'Failed to fetch 24hr tickers from Binance and fallback (retry in 15s)');
}

function calcCandleVolumesFromValues(open, high, low, close, totalVol, takerBuyVol = null) {
    const vol = Number(totalVol) || 0;
    const tbv = Number(takerBuyVol);

    if (Number.isFinite(tbv) && tbv >= 0 && vol >= 0) {
        const buyVol = Math.min(vol, tbv);
        const sellVol = Math.max(0, vol - buyVol);
        return { totalVol: vol, buyVol, sellVol };
    }

    const h = Number(high);
    const l = Number(low);
    const c = Number(close);
    const range = h - l;
    const ratio = range === 0 ? 0.5 : (c - l) / range;
    const buyVol = vol * ratio;
    const sellVol = vol - buyVol;
    return { totalVol: vol, buyVol, sellVol };
}

function calcRsiArray(closes, period = 6) {
    if (!Array.isArray(closes) || closes.length <= period) return [];
    const rsi = new Array(closes.length).fill(null);
    let gains = 0;
    let losses = 0;

    for (let i = 1; i <= period; i++) {
        const diff = closes[i] - closes[i - 1];
        if (diff > 0) gains += diff;
        else losses += Math.abs(diff);
    }

    let avgGain = gains / period;
    let avgLoss = losses / period;
    rsi[period] = avgLoss === 0 ? 100 : 100 - (100 / (1 + (avgGain / avgLoss)));

    for (let i = period + 1; i < closes.length; i++) {
        const diff = closes[i] - closes[i - 1];
        const gain = diff > 0 ? diff : 0;
        const loss = diff < 0 ? Math.abs(diff) : 0;
        avgGain = ((avgGain * (period - 1)) + gain) / period;
        avgLoss = ((avgLoss * (period - 1)) + loss) / period;
        rsi[i] = avgLoss === 0 ? 100 : 100 - (100 / (1 + (avgGain / avgLoss)));
    }
    return rsi;
}

function evaluateHourlyTrendAndRsi(hourlyKlines) {
    if (!Array.isArray(hourlyKlines) || hourlyKlines.length < 8) {
        return {
            validRsiEntry: true,
            weakExhaustedRebound: false,
            currentRsi: null,
            hourOpenPrice: null,
            reason: 'بيانات الساعة غير كافية'
        };
    }

    const lastHourKline = hourlyKlines[hourlyKlines.length - 1];
    const hourOpenPrice = parseFloat(lastHourKline[1]);
    const closes = hourlyKlines.map(c => parseFloat(c[4]));
    const rsiArr = calcRsiArray(closes, 6).filter(v => Number.isFinite(v));

    if (rsiArr.length < 3) {
        return {
            validRsiEntry: true,
            weakExhaustedRebound: false,
            currentRsi: null,
            hourOpenPrice: Number.isFinite(hourOpenPrice) ? hourOpenPrice : null,
            reason: 'RSI غير مكتمل'
        };
    }

    const currRsi = rsiArr[rsiArr.length - 1];
    const prevRsi = rsiArr[rsiArr.length - 2];
    const priorSlice = rsiArr.slice(-12, -1);

    const droppedFromOverbought = priorSlice.some(v => v >= 85) && currRsi < prevRsi && currRsi <= 80;
    const weakExhaustedRebound = droppedFromOverbought;
    const validRsiEntry = !weakExhaustedRebound;

    return {
        validRsiEntry,
        weakExhaustedRebound,
        currentRsi: Number(currRsi.toFixed(1)),
        hourOpenPrice: Number.isFinite(hourOpenPrice) ? hourOpenPrice : null,
        reason: droppedFromOverbought
            ? `RSI نازل من تشبع سابق (≥85) إلى ${currRsi.toFixed(1)}`
            : `شمعة الساعة فاعلة و RSI (${currRsi.toFixed(1)})`
    };
}

async function refreshHourlyMomentumForSymbol(sym, force = false) {
    const nowMs = Date.now();
    if (!force && areAllBinanceEndpointsCoolingDown(nowMs)) return null;
    const cached = hourlyMomentumCache[sym];
    if (!force && cached && cached.updatedAt > 0 && (nowMs - cached.updatedAt) < HOURLY_CACHE_TTL_MS) {
        return cached;
    }
    const klines1h = await fetchJsonWithFallback(`/api/v3/klines?symbol=${sym}&interval=1h&limit=24`, 2500);
    if (!Array.isArray(klines1h) || klines1h.length < 8) {
        const fallback = cached || {
            validRsiEntry: true,
            weakExhaustedRebound: false,
            currentRsi: null,
            hourOpenPrice: null,
            reason: 'غير متوفر'
        };
        fallback.updatedAt = nowMs;
        hourlyMomentumCache[sym] = fallback;
        return fallback;
    }
    const evalRes = evaluateHourlyTrendAndRsi(klines1h);
    const pack = Object.assign({ updatedAt: nowMs }, evalRes);
    hourlyMomentumCache[sym] = pack;
    return pack;
}

function calcZoneLiquidityFromHistory(closedCandles, targetLevel, bandRadius) {
    let buySum = 0;
    let sellSum = 0;
    let matchedCount = 0;
    const radius = Math.max(bandRadius, Math.abs(targetLevel) * 0.002, 0.000001);

    closedCandles.forEach(c => {
        const l = Number(c[3]);
        const h = Number(c[2]);
        if (l <= targetLevel + radius && h >= targetLevel - radius) {
            const vols = calcCandleVolumesFromValues(c[1], c[2], c[3], c[4], c[5], c[9]);
            buySum += vols.buyVol;
            sellSum += vols.sellVol;
            matchedCount++;
        }
    });

    if (matchedCount === 0) {
        closedCandles.slice(-6).forEach(c => {
            const vols = calcCandleVolumesFromValues(c[1], c[2], c[3], c[4], c[5], c[9]);
            buySum += vols.buyVol * 0.35;
            sellSum += vols.sellVol * 0.35;
        });
    }

    return {
        sellDominant: sellSum > buySum
    };
}

function analyzeHistoryForSymbol(klines) {
    if (!Array.isArray(klines) || klines.length < 5) {
        return { firstRes: null, isFastCoin: false, resistancesList: [] };
    }
    const curr = klines[klines.length - 1];
    const prev = klines[klines.length - 2];
    const closed = klines.slice(0, -1);

    const openPrice = parseFloat(curr[1]);
    const actualHigh = parseFloat(curr[2]);
    const currPrice = parseFloat(curr[4]);
    const prevHigh = parseFloat(prev[2]);
    if (!Number.isFinite(openPrice)) {
        return { firstRes: null, isFastCoin: false, resistancesList: [] };
    }

    const bearPushes = [];
    const allPushes = [];
    const bullPushes = [];
    const pushPcts = [];

    closed.forEach(c => {
        const o = parseFloat(c[1]);
        const h = parseFloat(c[2]);
        const close = parseFloat(c[4]);
        const push = Math.max(0, h - o);
        allPushes.push(push);
        if (close < o) bearPushes.push(push);
        else bullPushes.push(push);

        if (o > 0 && h > o) {
            pushPcts.push(((h - o) / o) * 100);
        }
    });

    const totalDays = Math.max(1, closed.length);
    const avgPushPct = pushPcts.length ? pushPcts.reduce((a, b) => a + b, 0) / pushPcts.length : 0;
    const fast5Count = pushPcts.filter(p => p >= 5.0).length;
    const fast8Count = pushPcts.filter(p => p >= 8.0).length;
    const fast5Rate = (fast5Count / totalDays) * 100;

    const todayPeak = Math.max(Number(currPrice) || 0, Number(actualHigh) || 0);
    const todayPushPct = (openPrice > 0 && todayPeak > openPrice)
        ? ((todayPeak - openPrice) / openPrice) * 100
        : 0;

    const isFastCoin = avgPushPct >= 6.5 || fast5Rate >= 35 || fast8Count >= 5 || todayPushPct >= 4.5;

    const avgAllPush = allPushes.reduce((a, b) => a + b, 0) / Math.max(1, allPushes.length);
    const avgBearPush = bearPushes.length ? bearPushes.reduce((a, b) => a + b, 0) / bearPushes.length : avgAllPush * 0.4;
    const avgBullPush = bullPushes.length ? bullPushes.reduce((a, b) => a + b, 0) / bullPushes.length : avgAllPush * 1.4;
    const maxBullPush = bullPushes.length ? Math.max(...bullPushes) : avgAllPush * 1.5;
    const deepPush = Math.max(avgBullPush, maxBullPush * 0.75);

    const lightHigh = openPrice + avgBearPush;
    const midHigh = openPrice + avgAllPush;
    const deepHigh = Math.max(openPrice + deepPush, prevHigh + (avgBearPush * 0.35));

    const liq1 = calcZoneLiquidityFromHistory(closed, lightHigh, avgBearPush * 0.35);
    const liq2 = calcZoneLiquidityFromHistory(closed, midHigh, avgAllPush * 0.35);
    const liq3 = calcZoneLiquidityFromHistory(closed, deepHigh, avgBearPush * 0.45);

    const resistancesList = [
        { price: lightHigh, sellDominant: liq1.sellDominant },
        { price: midHigh, sellDominant: liq2.sellDominant },
        { price: deepHigh, sellDominant: liq3.sellDominant }
    ].sort((a, b) => a.price - b.price);

    return {
        firstRes: Number(lightHigh.toFixed(6)),
        isFastCoin,
        resistancesList
    };
}

function evaluateFarSellLiquidity(currPrice, resistancesList) {
    if (!Array.isArray(resistancesList) || !currPrice || currPrice <= 0) {
        return { farSellLiquidity: true, distPct: 99.0 };
    }
    const nextSellWall = resistancesList.find(r => r.price > currPrice && r.sellDominant);
    if (!nextSellWall) {
        return { farSellLiquidity: true, distPct: 99.0 };
    }
    const distPct = ((nextSellWall.price - currPrice) / currPrice) * 100;
    return {
        farSellLiquidity: distPct > FAR_SELL_LIQUIDITY_MIN_PCT,
        distPct: Number(distPct.toFixed(2))
    };
}

function noteTickGap() {
    const nowMs = Date.now();
    if ((nowMs - lastPollAt) > GAP_THRESHOLD_MS) {
        graceUntil = nowMs + WAKE_GRACE_MS;
        Object.keys(state.watchers || {}).forEach(sym => {
            if (state.watchers[sym]) {
                state.watchers[sym].liveDippedBelowOpen = false;
                state.watchers[sym].nearOpenArmed = false;
                state.watchers[sym].armedForReclaim = false;
                state.watchers[sym].reclaimConfirmTicks = 0;
                state.watchers[sym].awaitingConfirmation = false;
                state.watchers[sym].confirmStartAt = null;
            }
        });
    }
    lastPollAt = nowMs;
}

async function fetchKlinesWithFallback(sym, interval = '1d', limit = 31) {
    return await fetchJsonWithFallback(`/api/v3/klines?symbol=${sym}&interval=${interval}&limit=${limit}`, 2500);
}

async function refreshAnalysisForSymbol(sym, expectedOpenTime) {
    if (areAllBinanceEndpointsCoolingDown(Date.now())) return null;
    const cfg = PAPER_TARGETS[sym];
    if (!cfg) return null;
    const cache = symbolAnalysisCache[sym];
    if (cache && cache.periodOpenTime === expectedOpenTime && Array.isArray(cache.resistancesList) && cache.resistancesList.length > 0) {
        return cache;
    }
    const data = await fetchKlinesWithFallback(sym, cfg.timeframe, 31);
    if (!Array.isArray(data) || data.length < 5) return cache;
    const curr = data[data.length - 1];
    const openTime = Number(curr[0]);
    const analysis = analyzeHistoryForSymbol(data);
    symbolAnalysisCache[sym] = {
        periodOpenTime: openTime,
        firstRes: analysis.firstRes,
        isFastCoin: analysis.isFastCoin,
        resistancesList: analysis.resistancesList
    };
    if (Number.isFinite(analysis.firstRes)) {
        state.resistances[sym] = analysis.firstRes;
    }
    return symbolAnalysisCache[sym];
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

    const nowMs = Date.now();
    const vols = calcCandleVolumesFromValues(openPrice, actualHigh, actualLow, currPrice, tick.totalVol, tick.takerBuyVol);
    state.prices[sym] = currPrice;

    let changed = evaluateOpenTradesForPrice(sym, currPrice, nowMs);

    const cache = symbolAnalysisCache[sym];
    if (!cache || cache.periodOpenTime !== periodOpenTime || !Array.isArray(cache.resistancesList) || !cache.resistancesList.length) {
        refreshAnalysisForSymbol(sym, periodOpenTime).catch(() => {});
    }
    const activeCache = (cache && cache.periodOpenTime === periodOpenTime) ? cache : null;
    const firstResistance = (activeCache && Number.isFinite(activeCache.firstRes))
        ? activeCache.firstRes
        : state.resistances[sym];
    const isFastCoin = activeCache ? Boolean(activeCache.isFastCoin) : false;
    const sellEval = evaluateFarSellLiquidity(currPrice, activeCache ? activeCache.resistancesList : []);
    const farSellLiquidity = sellEval.farSellLiquidity;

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

    const hMom = hourlyMomentumCache[sym] || {
        validRsiEntry: true,
        weakExhaustedRebound: false,
        currentRsi: null,
        hourOpenPrice: null,
        reason: 'بانتظار فحص شمعة الساعة و RSI'
    };
    refreshHourlyMomentumForSymbol(sym, false).catch(() => {});

    const now = new Date(nowMs);
    const isNearPeriodEnd = (now.getUTCHours() === 23 && now.getUTCMinutes() === 59 && now.getUTCSeconds() >= 55);
    const isInGrace = nowMs < graceUntil;

    const c15 = latestClosed15m[sym];
    const c15BullishAboveOpen = Boolean(
        c15
        && c15.openTime >= periodOpenTime
        && c15.closePrice > c15.openPrice
        && c15.closePrice > openPrice
    );

    const candle15mBuyDominant = c15 && c15.sellVol > 0
        ? (c15.takerBuyVol >= c15.sellVol * BUY_DOMINANCE_MIN_RATIO)
        : Boolean(c15 && c15.takerBuyVol > 0);
    const dayBuyDominant = vols.sellVol > 0
        ? (vols.buyVol >= vols.sellVol * DAY_BUY_DOMINANCE_MIN_RATIO)
        : (vols.buyVol > 0);
    const buyHigherThanSell = (ALLOW_BREAKOUT_WITH_SELL_DOMINANCE || ALLOW_BREAKOUT_WITHOUT_BUY_DOMINANCE)
        ? true
        : Boolean(candle15mBuyDominant && dayBuyDominant);
    const buyRatio = vols.sellVol > 0 ? Number((vols.buyVol / vols.sellVol).toFixed(2)) : (vols.buyVol > 0 ? 99 : 0);

    const aboveHourOpen = Number.isFinite(hMom.hourOpenPrice) && hMom.hourOpenPrice > 0
        ? currPrice >= hMom.hourOpenPrice
        : false;

    const dayPeakPrice = Math.max(currPrice, actualHigh);
    const dayRisePct = openPrice > 0 ? ((dayPeakPrice - openPrice) / openPrice) * 100 : 0;
    if (dayRisePct >= STRONG_PUMP_PCT) {
        w.hadStrongPumpToday = true;
    }
    const belowOpenNow = currPrice < openPrice;
    if (w.hadStrongPumpToday && belowOpenNow) {
        w.pumpedAndBrokenToday = true;
    }

    const nearOpenCeiling = openPrice * (1 + (NEAR_OPEN_PROXIMITY_PCT / 100));
    const nearOpenNow = currPrice >= openPrice && currPrice <= nearOpenCeiling;
    if (!belowOpenNow && dayPeakPrice > openPrice && nearOpenNow) {
        w.nearOpenArmed = true;
    }

    const rsiAllowed = Boolean(hMom.validRsiEntry) && !Boolean(hMom.weakExhaustedRebound);
    const hasOpenTradeForSymbol = state.trades.some(t => t.symbol === sym && t.status === 'OPEN');

    w.buyDominant = buyHigherThanSell;
    w.buyRatio = buyRatio;
    w.aboveHourOpen = aboveHourOpen;
    w.isFastCoin = isFastCoin;
    w.farSellLiquidity = farSellLiquidity;
    w.sellDistPct = sellEval.distPct;
    w.validRsiEntry = Boolean(hMom.validRsiEntry);
    w.weakExhaustedRebound = Boolean(hMom.weakExhaustedRebound);
    w.currentRsi = hMom.currentRsi;
    w.rsiReason = hMom.reason;

    if (actualLow < openPrice || belowOpenNow || w.nearOpenArmed) {
        w.dippedBelowOpen = true;
    }

    if (belowOpenNow) {
        w.reclaimConfirmTicks = 0;
        if (w.awaitingConfirmation) {
            w.awaitingConfirmation = false;
            w.confirmStartAt = null;
            w.pending15mCandleOpenTime = null;
            recordActivityLog(state, 'CANCEL', sym, 'هبوط السعر أسفل الافتتاح أثناء فترة التأكيد (60 ثانية)', {
                currPrice,
                openPrice
            });
        }
        if (!isInGrace && !w.pumpedAndBrokenToday && rsiAllowed) {
            w.liveDippedBelowOpen = true;
            w.armedForReclaim = true;
        }
    } else if (!w.pumpedAndBrokenToday && rsiAllowed && currPrice >= openPrice && buyHigherThanSell && isFastCoin && farSellLiquidity) {
        if (ALLOW_BREAKOUT_WITHOUT_OPEN_DIP || w.armedForReclaim || w.nearOpenArmed || w.liveDippedBelowOpen) {
            w.armedForReclaim = true;
            w.reclaimConfirmTicks = (w.reclaimConfirmTicks || 0) + 1;
        }
    } else if (w.armedForReclaim && (currPrice < openPrice || !rsiAllowed)) {
        w.reclaimConfirmTicks = 0;
    }

    if (!hasOpenTradeForSymbol && c15BullishAboveOpen && !w.pumpedAndBrokenToday && rsiAllowed && buyHigherThanSell) {
        if (!w.awaitingConfirmation || w.pending15mCandleOpenTime !== c15.openTime) {
            w.awaitingConfirmation = true;
            w.pending15mCandleOpenTime = c15.openTime;
            w.confirmStartAt = nowMs;
        } else if (currPrice < openPrice) {
            w.awaitingConfirmation = false;
            w.confirmStartAt = null;
            w.pending15mCandleOpenTime = null;
            recordActivityLog(state, 'CANCEL', sym, 'إلغاء فرصة الدخول لهبوط السعر أسفل الافتتاح قبل انتهاء 60 ثانية', {
                currPrice,
                openPrice
            });
        }
    } else if (w.awaitingConfirmation && currPrice < openPrice) {
        w.awaitingConfirmation = false;
        w.confirmStartAt = null;
        w.pending15mCandleOpenTime = null;
        recordActivityLog(state, 'CANCEL', sym, 'إلغاء فرصة الدخول بسبب هبوط السعر تحت الافتتاح', {
            currPrice,
            openPrice
        });
    }

    const wait60SecElapsed = Boolean(
        w.awaitingConfirmation
        && w.confirmStartAt
        && (nowMs - w.confirmStartAt) >= ENTRY_CONFIRM_DELAY_MS
    );
    const closed15mAboveOpen = Boolean(c15BullishAboveOpen && wait60SecElapsed && currPrice >= openPrice);
    w.closed15mAboveOpen = closed15mAboveOpen;

    const todayTradesCount = Array.isArray(state.trades)
        ? state.trades.filter(t => t && (!t.dayKey || t.dayKey === state.dayKey)).length
        : 0;
    const underDailyTradeCap = todayTradesCount < MAX_DAILY_TRADES;
    const underSymbolDailyCap = (w.cycleCount || 0) < MAX_TRADES_PER_SYMBOL_DAILY;
    const notBlockedAfterPumpBreak = !w.pumpedAndBrokenToday;
    const isSmallCapEligible = !cfg.maxPriceUsd || currPrice <= cfg.maxPriceUsd;
    const armedByDipOrProximity = Boolean(
        ALLOW_BREAKOUT_WITHOUT_OPEN_DIP
        || w.armedForReclaim
        || w.nearOpenArmed
        || w.liveDippedBelowOpen
    );
    const reclaimedOpenAbove = rsiAllowed
        && currPrice >= openPrice
        && buyHigherThanSell
        && isFastCoin
        && farSellLiquidity
        && closed15mAboveOpen
        && ((w.reclaimConfirmTicks || 0) >= CONFIRM_TICKS_REQUIRED);
    const cooldownPassed = !w.lastCloseAt || ((nowMs - w.lastCloseAt) >= COOLDOWN_MS);
    const canOpenFromReclaim = armedByDipOrProximity && reclaimedOpenAbove;

    w.lastTickCheck = {
        time: now.toISOString(),
        timeframe: cfg.timeframe,
        maxPriceUsd: cfg.maxPriceUsd,
        isSmallCapEligible,
        c15BullishAboveOpen,
        awaitingConfirmation: w.awaitingConfirmation,
        wait60SecElapsed,
        closed15mAboveOpen,
        notBlockedAfterPumpBreak,
        rsiAllowed,
        currentRsi: hMom.currentRsi,
        aboveHourOpen,
        openPrice,
        firstResistance,
        currPrice,
        buyHigherThanSell,
        buyRatio,
        isFastCoin,
        farSellLiquidity,
        sellDistPct: sellEval.distPct,
        tpTargetUsd: TP_TARGET_USD,
        protectArmUsd: PROTECT_ARM_USD,
        protectFloorUsd: PROTECT_FLOOR_USD,
        feeRatePct: FEE_RATE_PCT,
        todayTradesCount,
        maxDailyTrades: MAX_DAILY_TRADES,
        universeSize: SYMBOLS.length,
        underDailyTradeCap,
        underSymbolDailyCap,
        reclaimedOpenAbove,
        isInGrace,
        hasOpenTradeForSymbol
    };

    if (
        !hasOpenTradeForSymbol
        && !isInGrace
        && underDailyTradeCap
        && underSymbolDailyCap
        && notBlockedAfterPumpBreak
        && rsiAllowed
        && isSmallCapEligible
        && closed15mAboveOpen
        && cooldownPassed
        && canOpenFromReclaim
        && currPrice > 0
        && !isNearPeriodEnd
    ) {
        const maxSlippage = openPrice * MAX_OPEN_SLIPPAGE_PCT;
        const entryPrice = ((currPrice - openPrice) <= maxSlippage) ? openPrice : currPrice;
        const qty = Number((cfg.notionalUsd / entryPrice).toFixed(4));
        const targetPrice = entryPrice + (cfg.tpUsd / qty);
        const initPnlCalc = calcNetPnlAfterFees(entryPrice, currPrice, qty, cfg.notionalUsd, FEE_RATE_PCT);
        const tradeId = `${sym}_${cfg.timeframe}_${periodOpenTime}_${todayTradesCount + 1}_${nowMs}`;

        const newTrade = {
            id: tradeId,
            dayKey: state.dayKey,
            symbol: sym,
            label: cfg.label,
            timeframe: cfg.timeframe,
            side: 'LONG',
            notionalUsd: cfg.notionalUsd,
            feeRatePct: FEE_RATE_PCT,
            qty,
            cycle: todayTradesCount + 1,
            isReentry: false,
            periodOpenTime,
            openPrice,
            firstResistance,
            entryPrice,
            targetPrice,
            tpUsd: cfg.tpUsd,
            protectArmUsd: cfg.protectArmUsd,
            protectFloorUsd: cfg.protectFloorUsd,
            trailingFloorUsd: null,
            protectedArmed: false,
            peakPnl: Number(Math.max(0, initPnlCalc.netPnl).toFixed(2)),
            floatingNetPnl: initPnlCalc.netPnl,
            status: 'OPEN',
            closeReason: null,
            openedAt: new Date(nowMs).toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' }),
            closedAt: null,
            exitPrice: null,
            grossPnl: null,
            feesPaid: null,
            realizedPnl: null
        };

        updateTradeTrailingState(newTrade, initPnlCalc.netPnl);
        state.trades.unshift(newTrade);
        state.trades = state.trades.slice(0, MAX_DAILY_TRADES);

        const confirmedInserted = state.trades.some(t => t && t.id === tradeId);
        if (confirmedInserted) {
            w.armedForReclaim = false;
            w.nearOpenArmed = false;
            w.reclaimConfirmTicks = 0;
            w.liveDippedBelowOpen = false;
            w.awaitingConfirmation = false;
            w.confirmStartAt = null;
            w.pending15mCandleOpenTime = null;
            w.cycleCount += 1;
            w.lastSkipReason = null;

            recordActivityLog(state, 'ENTRY', sym, aboveHourOpen
                ? `دخول بعد إغلاق 15m وتأكيد 60ث (نسبة التنفيذ ${buyRatio}x) وفوق افتتاح الساعة`
                : `دخول بعد إغلاق 15m وتأكيد 60ث (نسبة التنفيذ ${buyRatio}x)`, {
                tradeId,
                entryPrice,
                aboveHourOpen,
                buyRatio,
                peakNetPnl: newTrade.peakPnl,
                trailingFloorUsd: newTrade.trailingFloorUsd ?? null
            });
            changed = true;
        }
    } else if (!hasOpenTradeForSymbol && currPrice >= openPrice) {
        const reasons = [];
        if (isInGrace) reasons.push('wake_grace');
        if (!underDailyTradeCap) reasons.push('daily_10_cap_reached');
        if (!underSymbolDailyCap) reasons.push('symbol_daily_once_used');
        if (!notBlockedAfterPumpBreak) reasons.push('pumped_and_broken_today');
        if (!rsiAllowed) reasons.push('invalid_rsi_direction');
        if (!isSmallCapEligible) reasons.push('price_above_1usd');
        if (!c15BullishAboveOpen) reasons.push('waiting_15m_bullish_close_above_open');
        else if (!wait60SecElapsed) reasons.push('waiting_60s_confirmation_after_15m_close');
        if (!farSellLiquidity) reasons.push('near_sell_liquidity');
        if (!isFastCoin) reasons.push('not_fast_coin');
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
        const analysis = analyzeHistoryForSymbol(klines);
        symbolAnalysisCache[sym] = {
            periodOpenTime: Number(currKline[0]),
            firstRes: analysis.firstRes,
            isFastCoin: analysis.isFastCoin,
            resistancesList: analysis.resistancesList
        };
        if (Number.isFinite(analysis.firstRes)) {
            state.resistances[sym] = analysis.firstRes;
        }
    }
    const tickObj = {
        periodOpenTime: Number(currKline[0]),
        openPrice: parseFloat(currKline[1]),
        actualHigh: parseFloat(currKline[2]),
        actualLow: parseFloat(currKline[3]),
        currPrice: parseFloat(currKline[4]),
        totalVol: parseFloat(currKline[5]),
        takerBuyVol: parseFloat(currKline[9])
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
        await refresh300CoinUniverse(false);
        if (!SYMBOLS.length) return;

        if (areAllBinanceEndpointsCoolingDown(Date.now())) {
            await syncPricesFromBybitFallback();
            return;
        }

        for (const sym of SYMBOLS) {
            if (areAllBinanceEndpointsCoolingDown(Date.now())) {
                await syncPricesFromBybitFallback();
                break;
            }
            const cfg = PAPER_TARGETS[sym];
            if (!cfg) continue;
            const data = await fetchKlinesWithFallback(sym, cfg.timeframe, 31);
            if (!latestClosed15m[sym] && !areAllBinanceEndpointsCoolingDown(Date.now())) {
                const k15 = await fetchKlinesWithFallback(sym, '15m', 2);
                if (Array.isArray(k15) && k15.length >= 2) {
                    const closed15 = k15[k15.length - 2];
                    const totalVol15 = parseFloat(closed15[5]) || 0;
                    const takerBuy15 = parseFloat(closed15[9]) || 0;
                    latestClosed15m[sym] = {
                        openTime: Number(closed15[0]),
                        openPrice: parseFloat(closed15[1]),
                        closePrice: parseFloat(closed15[4]),
                        totalVol: totalVol15,
                        takerBuyVol: takerBuy15,
                        sellVol: Math.max(0, totalVol15 - takerBuy15)
                    };
                }
            }
            if (data) {
                processSymbolKlines(sym, data);
            }
            await new Promise(resolve => setTimeout(resolve, POLL_STEP_DELAY_MS));
        }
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
    if (typeof globalThis.WebSocket !== 'function' || !SYMBOLS.length) {
        return;
    }

    const baseWs = BINANCE_WS_ENDPOINTS[wsEndpointIndex % BINANCE_WS_ENDPOINTS.length];
    const klineStreams = SYMBOLS.map(s => `${s.toLowerCase()}@kline_1d`);
    const kline15mStreams = SYMBOLS.map(s => `${s.toLowerCase()}@kline_15m`);
    const tradeStreams = SYMBOLS.map(s => `${s.toLowerCase()}@aggTrade`);
    const url = `${baseWs}?streams=${[...klineStreams, ...kline15mStreams, ...tradeStreams].join('/')}`;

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
            logInfo('WS', `Connected to ${baseWs} (${SYMBOLS.length} symbols)`);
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
                    if (k.i === '15m') {
                        if (k.x === true) {
                            const totalVol15 = parseFloat(k.v) || 0;
                            const takerBuy15 = parseFloat(k.V) || 0;
                            latestClosed15m[sym] = {
                                openTime: Number(k.t),
                                openPrice: parseFloat(k.o),
                                closePrice: parseFloat(k.c),
                                totalVol: totalVol15,
                                takerBuyVol: takerBuy15,
                                sellVol: Math.max(0, totalVol15 - takerBuy15)
                            };
                        }
                        return;
                    }
                    if (k.i !== cfg.timeframe) return;
                    latestPeriodCandle[sym] = {
                        periodOpenTime: Number(k.t),
                        openPrice: parseFloat(k.o),
                        actualHigh: parseFloat(k.h),
                        actualLow: parseFloat(k.l),
                        currPrice: parseFloat(k.c),
                        totalVol: parseFloat(k.v),
                        takerBuyVol: parseFloat(k.V)
                    };
                    processSymbolTickData(sym, latestPeriodCandle[sym]);
                    return;
                }

                if (data.e === 'aggTrade' && latestPeriodCandle[sym]) {
                    const tradePrice = parseFloat(data.p);
                    const tradeQty = parseFloat(data.q);
                    if (!Number.isFinite(tradePrice)) return;
                    const c = latestPeriodCandle[sym];
                    c.currPrice = tradePrice;
                    if (tradePrice > c.actualHigh) c.actualHigh = tradePrice;
                    if (tradePrice < c.actualLow) c.actualLow = tradePrice;
                    if (Number.isFinite(tradeQty) && tradeQty > 0) {
                        c.totalVol = (Number(c.totalVol) || 0) + tradeQty;
                        if (data.m === false) {
                            c.takerBuyVol = (Number(c.takerBuyVol) || 0) + tradeQty;
                        }
                    }
                    processSymbolTickData(sym, c);
                }
            } catch (e) {
                // تجاهل رسائل غير صالحة
            }
        });

        socket.addEventListener('error', () => {
            logInfo('WS', `Error on ${baseWs}, switching endpoint...`);
            wsEndpointIndex += 1;
            scheduleWsReconnect();
        });

        socket.addEventListener('close', () => {
            if (ws === socket) ws = null;
            logInfo('WS', `Closed ${baseWs}, scheduling reconnect...`);
            wsEndpointIndex += 1;
            scheduleWsReconnect();
        });
    } catch (err) {
        console.error('WebSocket init error:', err.message);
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
        let anyClosed = false;
        Object.keys(state.prices || {}).forEach(sym => {
            const p = Number(state.prices[sym]);
            if (Number.isFinite(p) && p > 0) {
                if (evaluateOpenTradesForPrice(sym, p, Date.now())) {
                    anyClosed = true;
                }
            }
        });
        if (anyClosed) saveState(state);

        return sendJson(res, 200, {
            dayKey: state.dayKey,
            universeCount: SYMBOLS.length || MAX_UNIVERSE_COINS,
            trades: state.trades,
            activityLogs: state.activityLogs || [],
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
                let stateChanged = false;

                if (parsed.action === 'reset') {
                    state = createFreshState(parsed.settings || state.settings);
                    initSymbolStructures(SYMBOLS);
                    stateChanged = true;
                    logInfo('API', 'State reset via POST /api/radar');
                } else if (parsed.action === 'settings' && parsed.settings) {
                    state.settings = sanitizeSettings(parsed.settings);
                    stateChanged = true;
                } else if (parsed.action === 'manual_close' && parsed.tradeId) {
                    if (closeTradeByIdManual(parsed.tradeId)) {
                        stateChanged = true;
                    }
                } else {
                    if (parsed.prices && typeof parsed.prices === 'object') {
                        Object.keys(parsed.prices).forEach(sym => {
                            const p = Number(parsed.prices[sym]);
                            if (Number.isFinite(p) && p > 0) {
                                state.prices[sym] = p;
                            }
                        });
                    }
                    if (Array.isArray(parsed.trades) && parsed.trades.length > 0) {
                        state.trades = mergeIncomingTradesSafely(state.trades, parsed.trades);
                        stateChanged = true;
                    }
                    Object.keys(state.prices || {}).forEach(sym => {
                        const p = Number(state.prices[sym]);
                        if (Number.isFinite(p) && p > 0) {
                            if (evaluateOpenTradesForPrice(sym, p, Date.now())) {
                                stateChanged = true;
                            }
                        }
                    });
                }

                if (stateChanged) {
                    saveState(state);
                }

                return sendJson(res, 200, {
                    dayKey: state.dayKey,
                    universeCount: SYMBOLS.length || MAX_UNIVERSE_COINS,
                    trades: state.trades,
                    activityLogs: state.activityLogs || [],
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
    logInfo('SERVER', `Listening on port ${PORT} | UTC Day: ${state.dayKey}`);
    refresh300CoinUniverse(true).finally(() => pollAllSymbols(true));
    connectBinanceWebSocket();
    setInterval(() => pollAllSymbols(false), FALLBACK_POLL_MS);
    startKeepAlivePing();
});
