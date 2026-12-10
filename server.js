const http = require('http');
const https = require('https');
const fs = require('fs');
const path = require('path');

const PORT = process.env.PORT || 3000;
const BINANCE_BASE = 'https://data-api.binance.vision';
const INDEX_FILE = path.join(__dirname, 'index.html');

const MAX_SYMBOL_PRICE_USD = 1.0;
const MAX_UNIVERSE_COINS = 200;
const MAX_DAILY_TRADES = 10;
const MAX_TRADES_PER_SYMBOL_DAILY = 1;
const FAR_SELL_LIQUIDITY_MIN_PCT = 3.5;
const DEEP_DUMP_BELOW_OPEN_PCT = 3.5;
const DEEP_DROP_BELOW_DAY_LOW_PCT = 3.5;
const PREV_CANDLE_EXTREME_MOVE_PCT = 5.0;
const TODAY_PUMP_BEFORE_BREAK_PCT = 5.0;
const NOTIONAL_USD = 1000;
const FEE_RATE_PCT = 0.1;
const TP_TARGET_USD = 30;
const PROTECT_ARM_USD = 10;
const PROTECT_FLOOR_USD = 10;
const STRONG_PUMP_PCT = 3.5;
const COOLDOWN_MS = 60000;
const CONFIRM_15M_AND_60S_REQUIRED = true;
const CONFIRM_TICKS_REQUIRED = 2;

const EXCLUDED_SUFFIXES = ['UPUSDT', 'DOWNUSDT', 'BULLUSDT', 'BEARUSDT'];
const EXCLUDED_EXACT = new Set([
    'USDCUSDT', 'FDUSDUSDT', 'BUSDUSDT', 'TUSDUSDT', 'USDPUSDT', 'DAIUSDT', 'EURUSDT', 'AEURUSDT'
]);
const SEED_COINS = [
    'PEPEUSDT', 'SHIBUSDT', 'FLOKIUSDT', 'BONKUSDT', 'WIFUSDT', 'SUIUSDT', 'SEIUSDT', 'APTUSDT', 'ARBUSDT', 'OPUSDT',
    'SANDUSDT', 'MANAUSDT', 'GALAUSDT', 'CHZUSDT', 'ENJUSDT', 'VETUSDT', 'ALGOUSDT', 'XLMUSDT', 'HBARUSDT', 'JASMYUSDT'
];

function getUtcDayKey(ts = Date.now()) {
    return new Date(ts).toISOString().slice(0, 10);
}

function formatTimeAr(ts = Date.now()) {
    return new Date(ts).toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit', second: '2-digit' });
}

function fetchJson(urlPath, timeoutMs = 6000) {
    return new Promise((resolve, reject) => {
        const fullUrl = `${BINANCE_BASE}${urlPath}`;
        const req = https.get(fullUrl, { timeout: timeoutMs }, res => {
            let body = '';
            res.on('data', chunk => { body += chunk; });
            res.on('end', () => {
                if (res.statusCode && res.statusCode >= 400) {
                    return reject(new Error(`HTTP ${res.statusCode} for ${urlPath}`));
                }
                try {
                    resolve(JSON.parse(body));
                } catch (e) {
                    reject(e);
                }
            });
        });
        req.on('timeout', () => {
            req.destroy();
            reject(new Error(`Timeout for ${urlPath}`));
        });
        req.on('error', reject);
    });
}

function calcCandleVolumes(c) {
    const totalVol = Number(c[5]) || 0;
    const takerBuyVol = Number(c[9]);
    if (Number.isFinite(takerBuyVol) && takerBuyVol >= 0 && totalVol >= 0) {
        const buyVol = Math.min(totalVol, takerBuyVol);
        const sellVol = Math.max(0, totalVol - buyVol);
        return { totalVol, buyVol, sellVol };
    }
    const high = Number(c[2]);
    const low = Number(c[3]);
    const close = Number(c[4]);
    const range = high - low;
    const ratio = range === 0 ? 0.5 : (close - low) / range;
    const buyVol = totalVol * ratio;
    const sellVol = totalVol - buyVol;
    return { totalVol, buyVol, sellVol };
}

function calcZoneLiquidity(closedCandles, targetLevel, bandRadius) {
    let buySum = 0;
    let sellSum = 0;
    let matchedCount = 0;
    const radius = Math.max(bandRadius, Math.abs(targetLevel) * 0.002, 0.000001);

    closedCandles.forEach(c => {
        const l = Number(c[3]);
        const h = Number(c[2]);
        if (l <= targetLevel + radius && h >= targetLevel - radius) {
            const vols = calcCandleVolumes(c);
            buySum += vols.buyVol;
            sellSum += vols.sellVol;
            matchedCount++;
        }
    });

    if (matchedCount === 0) {
        closedCandles.slice(-6).forEach(c => {
            const vols = calcCandleVolumes(c);
            buySum += vols.buyVol * 0.35;
            sellSum += vols.sellVol * 0.35;
        });
    }

    const total = buySum + sellSum;
    const sellPct = total > 0 ? Math.round((sellSum / total) * 100) : 50;
    return { sellDominant: sellSum > buySum, sellPct };
}

function evaluateSpeedTierMetrics(closedCandles, openPrice = 0, actualHigh = 0, currPrice = 0) {
    const pushPcts = [];
    closedCandles.forEach(c => {
        const o = parseFloat(c[1]);
        const h = parseFloat(c[2]);
        if (o > 0 && h > o) {
            pushPcts.push(((h - o) / o) * 100);
        }
    });

    const totalDays = Math.max(1, closedCandles.length);
    const avgPushPct = pushPcts.length ? pushPcts.reduce((a, b) => a + b, 0) / pushPcts.length : 0;
    const fast5Count = pushPcts.filter(p => p >= 5.0).length;
    const fast8Count = pushPcts.filter(p => p >= 8.0).length;
    const fast5Rate = (fast5Count / totalDays) * 100;

    const todayPeak = Math.max(Number(currPrice) || 0, Number(actualHigh) || 0);
    const todayPushPct = (openPrice > 0 && todayPeak > openPrice) ? ((todayPeak - openPrice) / openPrice) * 100 : 0;

    return avgPushPct >= 6.5 || fast5Rate >= 35 || fast8Count >= 5 || todayPushPct >= 4.5;
}

function evaluateSellLiquidityStatus(currPrice, resistances) {
    if (!Array.isArray(resistances) || !currPrice || currPrice <= 0) {
        return { state: 'FAR', distPct: 99.0 };
    }
    const nextSellWall = resistances.find(r => r.price > currPrice && r.sellDominant);
    if (!nextSellWall) {
        return { state: 'FAR', distPct: 99.0 };
    }
    const distPct = ((nextSellWall.price - currPrice) / currPrice) * 100;
    if (distPct <= 1.5) return { state: 'NEAR', distPct };
    if (distPct <= FAR_SELL_LIQUIDITY_MIN_PCT) return { state: 'MEDIUM', distPct };
    return { state: 'FAR', distPct };
}

function calcRsiSeries(closes, period = 6) {
    if (!Array.isArray(closes) || closes.length <= period) return [];
    const rsiValues = new Array(closes.length).fill(null);
    let gains = 0;
    let losses = 0;
    for (let i = 1; i <= period; i++) {
        const diff = closes[i] - closes[i - 1];
        if (diff > 0) gains += diff;
        else losses += Math.abs(diff);
    }
    let avgGain = gains / period;
    let avgLoss = losses / period;
    rsiValues[period] = avgLoss === 0 ? 100 : 100 - (100 / (1 + (avgGain / avgLoss)));
    for (let i = period + 1; i < closes.length; i++) {
        const diff = closes[i] - closes[i - 1];
        const gain = diff > 0 ? diff : 0;
        const loss = diff < 0 ? Math.abs(diff) : 0;
        avgGain = ((avgGain * (period - 1)) + gain) / period;
        avgLoss = ((avgLoss * (period - 1)) + loss) / period;
        rsiValues[i] = avgLoss === 0 ? 100 : 100 - (100 / (1 + (avgGain / avgLoss)));
    }
    return rsiValues;
}

function evaluateRsiEntry(rsiSeries) {
    if (!Array.isArray(rsiSeries) || rsiSeries.length < 2) {
        return { validRsiEntry: true, weakExhaustedRebound: false };
    }
    const idx = rsiSeries.length - 1;
    const curr = rsiSeries[idx];
    const prev = rsiSeries[idx - 1];
    const prev2 = idx >= 2 ? rsiSeries[idx - 2] : prev;
    if (!Number.isFinite(curr) || !Number.isFinite(prev)) {
        return { validRsiEntry: true, weakExhaustedRebound: false };
    }
    const priorSlice = rsiSeries.slice(Math.max(0, idx - 12), idx).filter(v => Number.isFinite(v));
    const droppedFromOverbought = priorSlice.some(v => v >= 85) && curr < prev && curr <= 80;
    const risingFromBelow = curr > prev && (prev <= 30 || prev2 <= 30 || (prev >= 40 && prev <= 80));
    return {
        validRsiEntry: !droppedFromOverbought && risingFromBelow,
        weakExhaustedRebound: droppedFromOverbought
    };
}

function calcNetPnlFromEntry(entryPrice, currPrice, qty, notionalUsd = NOTIONAL_USD, feeRatePct = FEE_RATE_PCT) {
    const ep = Number(entryPrice);
    const cp = Number(currPrice);
    const q = Number(qty);
    const gross = (Number.isFinite(ep) && Number.isFinite(cp) && Number.isFinite(q)) ? ((cp - ep) * q) : 0;
    const entryNotional = (Number.isFinite(ep) && Number.isFinite(q) && ep > 0 && q > 0) ? (ep * q) : notionalUsd;
    const exitNotional = (Number.isFinite(cp) && Number.isFinite(q) && cp > 0 && q > 0) ? (cp * q) : notionalUsd;
    const fees = (entryNotional * (feeRatePct / 100)) + (exitNotional * (feeRatePct / 100));
    return Number((gross - fees).toFixed(2));
}

function calcFeesPaid(entryPrice, exitPrice, qty, notionalUsd = NOTIONAL_USD, feeRatePct = FEE_RATE_PCT) {
    const ep = Number(entryPrice);
    const xp = Number(exitPrice);
    const q = Number(qty);
    const entryNotional = (Number.isFinite(ep) && Number.isFinite(q) && ep > 0 && q > 0) ? (ep * q) : notionalUsd;
    const exitNotional = (Number.isFinite(xp) && Number.isFinite(q) && xp > 0 && q > 0) ? (xp * q) : notionalUsd;
    return Number(((entryNotional * (feeRatePct / 100)) + (exitNotional * (feeRatePct / 100))).toFixed(2));
}

function computeTrailingFloorFromPeak(peakNetPnl, armUsd = PROTECT_ARM_USD, baseFloorUsd = PROTECT_FLOOR_USD) {
    const peak = Number(peakNetPnl);
    const arm = Math.max(10, Number(armUsd) || PROTECT_ARM_USD);
    const baseFloor = Math.max(10, Number(baseFloorUsd) || PROTECT_FLOOR_USD);
    if (!Number.isFinite(peak) || peak < arm) return null;
    if (peak >= 28) return Math.max(baseFloor, Number((peak - 8).toFixed(2)));
    if (peak >= 24) return Math.max(baseFloor, Number((peak - 6).toFixed(2)));
    if (peak >= 19) return Math.max(baseFloor, Number((peak - 4).toFixed(2)));
    if (peak >= 14) return Math.max(baseFloor, Number((peak - 3).toFixed(2)));
    return baseFloor;
}

function applyTrailingStateToTrade(trade, netPnl) {
    const armUsd = Math.max(10, Number(trade.protectArmUsd || PROTECT_ARM_USD));
    const baseFloorUsd = Math.max(10, Number(trade.protectFloorUsd || PROTECT_FLOOR_USD));
    let changed = false;
    const prevPeak = Number.isFinite(Number(trade.peakPnl)) ? Number(trade.peakPnl) : 0;
    const nextPeak = Number(Math.max(prevPeak, Number(netPnl) || 0).toFixed(2));
    if (nextPeak > prevPeak) {
        trade.peakPnl = nextPeak;
        changed = true;
    }
    if (trade.peakPnl >= armUsd) {
        if (!trade.protectedArmed) {
            trade.protectedArmed = true;
            changed = true;
        }
        const nextFloor = computeTrailingFloorFromPeak(trade.peakPnl, armUsd, baseFloorUsd);
        const prevFloor = Number.isFinite(Number(trade.trailingFloorUsd)) ? Number(trade.trailingFloorUsd) : baseFloorUsd;
        const mergedFloor = nextFloor !== null ? Math.max(prevFloor, nextFloor) : prevFloor;
        if (!Number.isFinite(Number(trade.trailingFloorUsd)) || mergedFloor > prevFloor) {
            trade.trailingFloorUsd = Number(mergedFloor.toFixed(2));
            changed = true;
        }
    }
    return changed;
}

function reconcileTradePair(cur, inc) {
    if (!cur) return inc;
    if (!inc) return cur;
    if (cur.status === 'CLOSED' && inc.status !== 'CLOSED') return cur;
    if (inc.status === 'CLOSED' && cur.status !== 'CLOSED') return inc;

    const merged = Object.assign({}, inc, cur);
    merged.peakPnl = Number(Math.max(Number(cur.peakPnl) || 0, Number(inc.peakPnl) || 0).toFixed(2));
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

function mergeTradesPreservingHighs(existingTrades, incomingTrades) {
    const baseList = Array.isArray(existingTrades) ? existingTrades : [];
    const incList = Array.isArray(incomingTrades) ? incomingTrades : [];
    if (!incList.length) return baseList.slice(0, MAX_DAILY_TRADES);

    const map = new Map();
    baseList.forEach(t => {
        if (t && t.id) map.set(t.id, Object.assign({}, t));
    });
    incList.forEach(inc => {
        if (!inc || !inc.id) return;
        map.set(inc.id, reconcileTradePair(map.get(inc.id), inc));
    });

    const list = Array.from(map.values());
    list.sort((a, b) => {
        const cycleDiff = (Number(b.cycle) || 0) - (Number(a.cycle) || 0);
        if (cycleDiff !== 0) return cycleDiff;
        const aTs = Number(String(a.id || '').split('_').pop()) || 0;
        const bTs = Number(String(b.id || '').split('_').pop()) || 0;
        return bTs - aTs;
    });
    return list.slice(0, MAX_DAILY_TRADES);
}

const serverState = {
    dayKey: getUtcDayKey(),
    universeSymbols: [...SEED_COINS],
    lastUniverseRefresh: 0,
    trades: [],
    activityLogs: [],
    settings: { trailGuard: false, rebreakGuard: false, closeAtHourEnd: false, closeAtFirstRes: false },
    watchers: {},
    prices: {},
    resistances: {},
    isPolling: false,
    lastPollAt: 0
};

function appendActivityLog(entry) {
    const item = Object.assign({
        id: `log_${Date.now()}_${Math.random().toString(36).slice(2, 7)}`,
        timeAr: formatTimeAr(Date.now()),
        ts: Date.now()
    }, entry);
    const duplicate = serverState.activityLogs.some(
        x => x.type === item.type
            && x.symbol === item.symbol
            && x.reason === item.reason
            && Math.abs((x.ts || 0) - item.ts) < 4000
    );
    if (!duplicate) {
        serverState.activityLogs.unshift(item);
        serverState.activityLogs = serverState.activityLogs.slice(0, 120);
    }
}

function resetDailyStateIfNeeded() {
    const today = getUtcDayKey();
    if (serverState.dayKey !== today) {
        serverState.dayKey = today;
        serverState.trades = [];
        serverState.activityLogs = [];
        serverState.watchers = {};
    }
}

function ensureWatcher(sym) {
    if (!serverState.watchers[sym]) {
        serverState.watchers[sym] = {
            timeframe: '1d',
            periodOpenTime: null,
            dippedBelowOpen: false,
            armedForReclaim: false,
            reclaimConfirmTicks: 0,
            last15mCandleOpenTime: null,
            last15mClosedAboveOpen: false,
            buyDominant: false,
            isFastCoin: false,
            farSellLiquidity: false,
            sellDistPct: null,
            hadStrongPumpToday: false,
            pumpedAndBrokenToday: false,
            deepDumpedToday: false,
            prevCandleBlocked: false,
            pumpAndDistributionToday: false,
            validRsiEntry: true,
            weakExhaustedRebound: false,
            cycleCount: 0,
            lastCloseAt: 0
        };
    }
    return serverState.watchers[sym];
}

async function refreshUniverseSymbols(force = false) {
    const now = Date.now();
    if (!force && serverState.universeSymbols.length >= 20 && (now - serverState.lastUniverseRefresh) < 300000) {
        return serverState.universeSymbols;
    }
    try {
        const tickers = await fetchJson('/api/v3/ticker/24hr', 7000);
        if (!Array.isArray(tickers)) return serverState.universeSymbols;

        const filtered = tickers
            .filter(t => {
                const sym = String(t.symbol || '');
                if (!sym.endsWith('USDT')) return false;
                if (EXCLUDED_EXACT.has(sym)) return false;
                if (EXCLUDED_SUFFIXES.some(suf => sym.endsWith(suf))) return false;
                const lastPrice = parseFloat(t.lastPrice);
                const quoteVol = parseFloat(t.quoteVolume);
                if (!Number.isFinite(lastPrice) || lastPrice <= 0 || lastPrice > MAX_SYMBOL_PRICE_USD) return false;
                if (!Number.isFinite(quoteVol) || quoteVol <= 0) return false;
                return true;
            })
            .sort((a, b) => parseFloat(b.quoteVolume) - parseFloat(a.quoteVolume))
            .slice(0, MAX_UNIVERSE_COINS)
            .map(t => String(t.symbol));

        if (filtered.length > 0) {
            serverState.universeSymbols = filtered;
            serverState.lastUniverseRefresh = now;
        }
    } catch (e) {
        console.error('Universe refresh error:', e.message);
    }
    return serverState.universeSymbols;
}

function closeTradeOnServer(t, reason, netPnlValue, exitPrice, watcher, nowMs) {
    const closedNet = Number(netPnlValue.toFixed(2));
    t.status = 'CLOSED';
    t.closeReason = reason;
    t.exitPrice = exitPrice;
    t.realizedPnl = closedNet;
    t.closedAt = new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' });
    watcher.lastCloseAt = nowMs;
    if (reason.includes('حماية') || reason.includes('30')) {
        watcher.pumpedAndBrokenToday = true;
    }

    appendActivityLog({
        type: 'CLOSE',
        symbol: t.symbol,
        reason,
        netPnl: closedNet,
        peakNetPnl: Number(t.peakPnl || 0),
        trailingFloorUsd: Number.isFinite(Number(t.trailingFloorUsd)) ? Number(t.trailingFloorUsd) : null,
        feesPaid: calcFeesPaid(t.entryPrice, exitPrice, t.qty, t.notionalUsd || NOTIONAL_USD, t.feeRatePct || FEE_RATE_PCT),
        entryPrice: Number(t.entryPrice),
        exitPrice: Number(exitPrice)
    });
}

async function evaluateSymbolAndManageTrades(sym, klines1d, klines15m = null, klines1h = null) {
    resetDailyStateIfNeeded();
    if (!Array.isArray(klines1d) || klines1d.length < 5) return;

    const curr = klines1d[klines1d.length - 1];
    const prev = klines1d[klines1d.length - 2];
    const closed = klines1d.slice(0, -1);

    const periodOpenTime = Number(curr[0]);
    const openPrice = parseFloat(curr[1]);
    const actualHigh = parseFloat(curr[2]);
    const actualLow = parseFloat(curr[3]);
    const currPrice = parseFloat(curr[4]);
    const prevOpen = parseFloat(prev[1]);
    const prevHigh = parseFloat(prev[2]);
    const prevLow = parseFloat(prev[3]);
    const prevClose = parseFloat(prev[4]);

    if (!Number.isFinite(currPrice) || currPrice <= 0 || currPrice > MAX_SYMBOL_PRICE_USD) return;
    serverState.prices[sym] = currPrice;

    const vols = calcCandleVolumes(curr);
    const watcher = ensureWatcher(sym);
    const nowMs = Date.now();

    if (watcher.periodOpenTime !== periodOpenTime) {
        watcher.timeframe = '1d';
        watcher.periodOpenTime = periodOpenTime;
        watcher.dippedBelowOpen = false;
        watcher.armedForReclaim = false;
        watcher.reclaimConfirmTicks = 0;
        watcher.last15mCandleOpenTime = null;
        watcher.last15mClosedAboveOpen = false;
        watcher.hadStrongPumpToday = false;
        watcher.pumpedAndBrokenToday = false;
        watcher.deepDumpedToday = false;
        watcher.prevCandleBlocked = false;
        watcher.pumpAndDistributionToday = false;
        watcher.validRsiEntry = true;
        watcher.weakExhaustedRebound = false;
        watcher.cycleCount = 0;
        watcher.lastCloseAt = 0;
    }

    // 1) فحص شمعة أمس (prev 1D)
    const prevRisePct = prevOpen > 0 ? Math.max(0, ((prevHigh - prevOpen) / prevOpen) * 100) : 0;
    const prevDropPct = prevOpen > 0 ? Math.max(0, ((prevOpen - prevLow) / prevOpen) * 100) : 0;
    const prevHighToLowPct = prevLow > 0 ? ((prevHigh - prevLow) / prevLow) * 100 : 0;
    const prevPumpedStrongly = prevRisePct >= PREV_CANDLE_EXTREME_MOVE_PCT
        || (prevOpen > 0 && ((prevClose - prevOpen) / prevOpen) * 100 >= PREV_CANDLE_EXTREME_MOVE_PCT);
    const prevCandleBlocked = prevDropPct >= PREV_CANDLE_EXTREME_MOVE_PCT
        || prevRisePct >= PREV_CANDLE_EXTREME_MOVE_PCT
        || prevHighToLowPct >= (PREV_CANDLE_EXTREME_MOVE_PCT * 1.6);
    watcher.prevCandleBlocked = prevCandleBlocked;

    // 2) ارتفاع أمس + تصريف/سيطرة بيع أو هبوط تحت الافتتاح اليوم
    const todayDistribution = vols.sellVol > vols.buyVol || currPrice < openPrice;
    const pumpAndDistributionToday = prevPumpedStrongly && todayDistribution;
    watcher.pumpAndDistributionToday = pumpAndDistributionToday;

    // 3) صعود قوي اليوم ثم كسر الافتتاح
    const dayPeakPrice = Math.max(currPrice, actualHigh);
    const dayRisePct = openPrice > 0 ? ((dayPeakPrice - openPrice) / openPrice) * 100 : 0;
    if (dayRisePct >= Math.max(STRONG_PUMP_PCT, TODAY_PUMP_BEFORE_BREAK_PCT)) {
        watcher.hadStrongPumpToday = true;
    }
    if (watcher.hadStrongPumpToday && currPrice < openPrice) {
        watcher.pumpedAndBrokenToday = true;
    }

    // المستويات والسيولة
    const bullDrops = [];
    const allDrops = [];
    const bearDrops = [];
    const bearPushes = [];
    const allPushes = [];
    const bullPushes = [];

    closed.forEach(c => {
        const o = parseFloat(c[1]);
        const h = parseFloat(c[2]);
        const l = parseFloat(c[3]);
        const close = parseFloat(c[4]);
        allDrops.push(Math.max(0, o - l));
        if (close >= o) bullDrops.push(Math.max(0, o - l));
        else bearDrops.push(Math.max(0, o - l));

        allPushes.push(Math.max(0, h - o));
        if (close < o) bearPushes.push(Math.max(0, h - o));
        else bullPushes.push(Math.max(0, h - o));
    });

    const avgBull = bullDrops.length ? bullDrops.reduce((a, b) => a + b, 0) / bullDrops.length : allDrops.reduce((a, b) => a + b, 0) * 0.4;
    const avgAll = allDrops.reduce((a, b) => a + b, 0) / Math.max(1, allDrops.length);
    const maxBearDrop = bearDrops.length ? Math.max(...bearDrops) : avgAll * 1.5;
    const avgBear = bearDrops.length ? bearDrops.reduce((a, b) => a + b, 0) / bearDrops.length : avgAll * 1.4;
    const deepDrop = Math.max(avgBear, maxBearDrop * 0.75);
    const deepLow = Math.min(openPrice - deepDrop, prevLow - (avgBull * 0.35));

    // 4) هبوط كبير تحت قاع اليوم نفسه أو تحت الافتتاح أو كسر القاع العميق
    const lowestBelowOpen = Math.min(Number.isFinite(actualLow) ? actualLow : currPrice, currPrice);
    const dropPctBelowOpen = (openPrice > 0 && lowestBelowOpen < openPrice)
        ? ((openPrice - lowestBelowOpen) / openPrice) * 100
        : 0;
    const dropPctBelowDayLow = (Number.isFinite(actualLow) && actualLow > 0 && currPrice < actualLow)
        ? ((actualLow - currPrice) / actualLow) * 100
        : 0;
    const hitDeepLowZone = Number.isFinite(deepLow) && (actualLow < deepLow || currPrice < deepLow);

    if (
        dropPctBelowOpen >= DEEP_DUMP_BELOW_OPEN_PCT
        || dropPctBelowDayLow >= DEEP_DROP_BELOW_DAY_LOW_PCT
        || hitDeepLowZone
    ) {
        watcher.deepDumpedToday = true;
    }

    const avgBearPush = bearPushes.length ? bearPushes.reduce((a, b) => a + b, 0) / bearPushes.length : allPushes.reduce((a, b) => a + b, 0) * 0.4;
    const avgAllPush = allPushes.reduce((a, b) => a + b, 0) / Math.max(1, allPushes.length);
    const maxBullPush = bullPushes.length ? Math.max(...bullPushes) : avgAllPush * 1.5;
    const avgBullPush = bullPushes.length ? bullPushes.reduce((a, b) => a + b, 0) / bullPushes.length : avgAllPush * 1.4;
    const deepPush = Math.max(avgBullPush, maxBullPush * 0.75);

    const lightHigh = openPrice + avgBearPush;
    const midHigh = openPrice + avgAllPush;
    const deepHigh = Math.max(openPrice + deepPush, prevHigh + (avgBearPush * 0.35));

    const rliqLight = calcZoneLiquidity(closed, lightHigh, avgBearPush * 0.35);
    const rliqMid = calcZoneLiquidity(closed, midHigh, avgAllPush * 0.35);
    const rliqDeep = calcZoneLiquidity(closed, deepHigh, avgBearPush * 0.45);

    const resistancesList = [
        { price: lightHigh, sellDominant: rliqLight.sellDominant },
        { price: midHigh, sellDominant: rliqMid.sellDominant },
        { price: deepHigh, sellDominant: rliqDeep.sellDominant }
    ].sort((a, b) => a.price - b.price);

    serverState.resistances[sym] = lightHigh;

    const isFastCoin = evaluateSpeedTierMetrics(closed, openPrice, actualHigh, currPrice);
    const sellEval = evaluateSellLiquidityStatus(currPrice, resistancesList);
    const farSellLiquidity = sellEval.state === 'FAR';
    const buyHigherThanSell = vols.buyVol > vols.sellVol;

    let rsiEval = { validRsiEntry: true, weakExhaustedRebound: false };
    if (Array.isArray(klines1h) && klines1h.length > 7) {
        const closes1h = klines1h.map(c => parseFloat(c[4]));
        rsiEval = evaluateRsiEntry(calcRsiSeries(closes1h, 6));
    }

    let closed15mAboveOpen = true;
    let last15mOpenTime = watcher.last15mCandleOpenTime;
    if (CONFIRM_15M_AND_60S_REQUIRED && Array.isArray(klines15m) && klines15m.length >= 2) {
        const prev15m = klines15m[klines15m.length - 2];
        const prev15mOpenTime = Number(prev15m[0]);
        const prev15mOpen = parseFloat(prev15m[1]);
        const prev15mClose = parseFloat(prev15m[4]);
        last15mOpenTime = prev15mOpenTime;
        closed15mAboveOpen = prev15mClose >= prev15mOpen && prev15mClose >= openPrice;
    }

    watcher.buyDominant = buyHigherThanSell;
    watcher.isFastCoin = isFastCoin;
    watcher.farSellLiquidity = farSellLiquidity;
    watcher.sellDistPct = sellEval.distPct;
    watcher.validRsiEntry = rsiEval.validRsiEntry;
    watcher.weakExhaustedRebound = rsiEval.weakExhaustedRebound;
    watcher.last15mCandleOpenTime = last15mOpenTime;
    watcher.last15mClosedAboveOpen = closed15mAboveOpen;

    const isBlockedByFilters = prevCandleBlocked
        || pumpAndDistributionToday
        || watcher.pumpedAndBrokenToday
        || watcher.deepDumpedToday;

    if (isBlockedByFilters) {
        watcher.armedForReclaim = false;
        watcher.reclaimConfirmTicks = 0;
        watcher.dippedBelowOpen = false;
    }

    const rsiAllowed = Boolean(rsiEval.validRsiEntry) && !Boolean(rsiEval.weakExhaustedRebound);
    const allEntryConditionsMet = !isBlockedByFilters
        && rsiAllowed
        && closed15mAboveOpen
        && currPrice >= openPrice
        && buyHigherThanSell
        && isFastCoin
        && farSellLiquidity;

    const belowOpenNow = currPrice < openPrice;
    if (belowOpenNow) {
        watcher.reclaimConfirmTicks = 0;
        if (!isBlockedByFilters && rsiAllowed) {
            watcher.dippedBelowOpen = true;
            watcher.armedForReclaim = true;
        }
    } else if (watcher.armedForReclaim && allEntryConditionsMet) {
        watcher.reclaimConfirmTicks = (watcher.reclaimConfirmTicks || 0) + 1;
    } else if (!isBlockedByFilters && rsiAllowed && actualLow < openPrice && !watcher.armedForReclaim) {
        watcher.dippedBelowOpen = true;
        watcher.armedForReclaim = true;
        watcher.reclaimConfirmTicks = allEntryConditionsMet ? 1 : 0;
    }

    // إدارة الصفقات المفتوحة
    serverState.trades.forEach(t => {
        if (t.symbol === sym && t.status === 'OPEN') {
            const tpTarget = Number(t.tpUsd || TP_TARGET_USD);
            const netPnl = calcNetPnlFromEntry(t.entryPrice, currPrice, t.qty, t.notionalUsd || NOTIONAL_USD, t.feeRatePct || FEE_RATE_PCT);
            t.floatingNetPnl = netPnl;
            applyTrailingStateToTrade(t, netPnl);

            if (netPnl >= tpTarget) {
                closeTradeOnServer(
                    t,
                    `إغلاق نهائي عند صافي ربح $${tpTarget} بعد الرسوم (قمة $${t.peakPnl || netPnl})`,
                    netPnl,
                    currPrice,
                    watcher,
                    nowMs
                );
                watcher.armedForReclaim = false;
                watcher.reclaimConfirmTicks = 0;
                return;
            }

            if (t.protectedArmed && Number.isFinite(Number(t.trailingFloorUsd)) && netPnl <= Number(t.trailingFloorUsd)) {
                closeTradeOnServer(
                    t,
                    `حماية أرباح متحركة (قمة $${t.peakPnl} • حد الحماية $${t.trailingFloorUsd} • صافي $${netPnl})`,
                    netPnl,
                    currPrice,
                    watcher,
                    nowMs
                );
                watcher.armedForReclaim = false;
                watcher.reclaimConfirmTicks = 0;
            }
        }
    });

    const hasOpenTradeForSymbol = serverState.trades.some(t => t.symbol === sym && t.status === 'OPEN');
    const underDailyCap = serverState.trades.length < MAX_DAILY_TRADES;
    const underSymbolDailyCap = (watcher.cycleCount || 0) < MAX_TRADES_PER_SYMBOL_DAILY;
    const cooldownPassed = !watcher.lastCloseAt || ((nowMs - watcher.lastCloseAt) >= COOLDOWN_MS);
    const confirmedTicksOk = (watcher.reclaimConfirmTicks || 0) >= CONFIRM_TICKS_REQUIRED;

    if (
        !hasOpenTradeForSymbol
        && underDailyCap
        && underSymbolDailyCap
        && !isBlockedByFilters
        && rsiAllowed
        && cooldownPassed
        && watcher.dippedBelowOpen
        && watcher.armedForReclaim
        && allEntryConditionsMet
        && confirmedTicksOk
    ) {
        watcher.armedForReclaim = false;
        watcher.reclaimConfirmTicks = 0;
        watcher.cycleCount += 1;

        const maxSlippage = openPrice * 0.0005;
        const entryPrice = ((currPrice - openPrice) <= maxSlippage) ? openPrice : currPrice;
        const qty = Number((NOTIONAL_USD / entryPrice).toFixed(4));
        const targetPrice = entryPrice + (TP_TARGET_USD / qty);
        const initNet = calcNetPnlFromEntry(entryPrice, currPrice, qty, NOTIONAL_USD, FEE_RATE_PCT);

        const newTrade = {
            id: `${sym}_1d_${periodOpenTime}_${serverState.trades.length + 1}_${Date.now()}`,
            symbol: sym,
            label: sym.replace(/USDT$/, ''),
            timeframe: '1d',
            side: 'LONG',
            notionalUsd: NOTIONAL_USD,
            feeRatePct: FEE_RATE_PCT,
            qty,
            cycle: serverState.trades.length + 1,
            isReentry: false,
            periodOpenTime,
            openPrice,
            firstResistance: lightHigh,
            entryPrice,
            targetPrice,
            tpUsd: TP_TARGET_USD,
            protectArmUsd: PROTECT_ARM_USD,
            protectFloorUsd: PROTECT_FLOOR_USD,
            trailingFloorUsd: null,
            protectedArmed: false,
            peakPnl: Number(Math.max(0, initNet).toFixed(2)),
            floatingNetPnl: initNet,
            status: 'OPEN',
            closeReason: null,
            openedAt: new Date().toLocaleTimeString('ar-SA', { hour: '2-digit', minute: '2-digit' }),
            closedAt: null,
            exitPrice: null,
            realizedPnl: null
        };
        applyTrailingStateToTrade(newTrade, initNet);
        serverState.trades.unshift(newTrade);
        serverState.trades = serverState.trades.slice(0, MAX_DAILY_TRADES);

        const totalVol = vols.buyVol + vols.sellVol;
        const buyRatio = totalVol > 0 ? Number((vols.buyVol / Math.max(1, vols.sellVol)).toFixed(2)) : 1;

        appendActivityLog({
            type: 'ENTRY',
            symbol: sym,
            reason: 'دخول بعد كسر الافتتاح ثم إغلاق 15m وتأكيد 60 ثانية وتحقق الفلاتر',
            peakNetPnl: Number(newTrade.peakPnl || 0),
            trailingFloorUsd: Number.isFinite(Number(newTrade.trailingFloorUsd)) ? Number(newTrade.trailingFloorUsd) : null,
            buyRatio,
            entryPrice: Number(entryPrice)
        });
    }
}

async function pollUniverseOnce() {
    if (serverState.isPolling) return;
    serverState.isPolling = true;
    try {
        resetDailyStateIfNeeded();
        const symbols = await refreshUniverseSymbols(false);
        const batchSize = 20;

        for (let i = 0; i < symbols.length; i += batchSize) {
            const batch = symbols.slice(i, i + batchSize);
            await Promise.all(batch.map(async sym => {
                try {
                    const klines1d = await fetchJson(`/api/v3/klines?symbol=${sym}&interval=1d&limit=31`, 5000);
                    if (!Array.isArray(klines1d) || klines1d.length < 5) return;

                    const curr1d = klines1d[klines1d.length - 1];
                    const openPrice = parseFloat(curr1d[1]);
                    const currPrice = parseFloat(curr1d[4]);
                    const actualLow = parseFloat(curr1d[3]);
                    const actualHigh = parseFloat(curr1d[2]);
                    const vols = calcCandleVolumes(curr1d);
                    const watcher = ensureWatcher(sym);

                    let klines15m = null;
                    let klines1h = null;
                    const nearReclaimOrOpen = currPrice >= openPrice * 0.992 && vols.buyVol > vols.sellVol;
                    const hasOpen = serverState.trades.some(t => t.symbol === sym && t.status === 'OPEN');

                    if (!hasOpen && (nearReclaimOrOpen || watcher.armedForReclaim || actualLow < openPrice)) {
                        [klines15m, klines1h] = await Promise.all([
                            fetchJson(`/api/v3/klines?symbol=${sym}&interval=15m&limit=4`, 4500).catch(() => null),
                            fetchJson(`/api/v3/klines?symbol=${sym}&interval=1h&limit=20`, 4500).catch(() => null)
                        ]);
                    }

                    await evaluateSymbolAndManageTrades(sym, klines1d, klines15m, klines1h);
                } catch (_) {
                    // تجاهل أخطاء العملات الفردية
                }
            }));
        }
        serverState.lastPollAt = Date.now();
    } finally {
        serverState.isPolling = false;
    }
}

function readRequestBody(req) {
    return new Promise((resolve, reject) => {
        let raw = '';
        req.on('data', chunk => { raw += chunk; });
        req.on('end', () => {
            if (!raw) return resolve({});
            try {
                resolve(JSON.parse(raw));
            } catch (e) {
                reject(e);
            }
        });
        req.on('error', reject);
    });
}

const server = http.createServer(async (req, res) => {
    const urlPath = (req.url || '/').split('?')[0];

    if (req.method === 'GET' && (urlPath === '/' || urlPath === '/index.html')) {
        fs.readFile(INDEX_FILE, 'utf8', (err, html) => {
            if (err) {
                res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
                return res.end('تعذر قراءة ملف index.html');
            }
            res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
            res.end(html);
        });
        return;
    }

    if (req.method === 'POST' && urlPath === '/api/radar') {
        try {
            resetDailyStateIfNeeded();
            const body = await readRequestBody(req);
            const action = body.action || 'tick';

            if (action === 'reset') {
                serverState.trades = [];
                serverState.activityLogs = [];
                serverState.watchers = {};
            } else if (Array.isArray(body.trades) && body.trades.length > 0) {
                serverState.trades = mergeTradesPreservingHighs(serverState.trades, body.trades);
            }

            if (body.prices && typeof body.prices === 'object') {
                Object.entries(body.prices).forEach(([k, v]) => {
                    const num = Number(v);
                    if (Number.isFinite(num) && num > 0) serverState.prices[k] = num;
                });
            }

            if (action === 'manual_close' && body.tradeId) {
                const nowMs = Date.now();
                serverState.trades.forEach(t => {
                    if (t && t.id === body.tradeId && t.status === 'OPEN') {
                        const exitP = Number(serverState.prices[t.symbol] ?? t.entryPrice);
                        const netPnl = calcNetPnlFromEntry(t.entryPrice, exitP, t.qty, t.notionalUsd || NOTIONAL_USD, t.feeRatePct || FEE_RATE_PCT);
                        const w = ensureWatcher(t.symbol);
                        applyTrailingStateToTrade(t, netPnl);
                        closeTradeOnServer(t, `إغلاق يدوي (قمة $${t.peakPnl || 0})`, netPnl, exitP, w, nowMs);
                    }
                });
            }

            if (!serverState.isPolling && (Date.now() - serverState.lastPollAt) > 2500) {
                pollUniverseOnce().catch(() => {});
            }

            res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
            res.end(JSON.stringify({
                ok: true,
                dayKey: serverState.dayKey,
                universeCount: serverState.universeSymbols.length,
                trades: serverState.trades,
                activityLogs: serverState.activityLogs,
                prices: serverState.prices,
                resistances: serverState.resistances,
                watchers: serverState.watchers,
                settings: serverState.settings
            }));
        } catch (e) {
            res.writeHead(400, { 'Content-Type': 'application/json; charset=utf-8' });
            res.end(JSON.stringify({ ok: false, error: e.message }));
        }
        return;
    }

    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Not Found');
});

server.listen(PORT, async () => {
    console.log(`Radar server running on http://localhost:${PORT}`);
    await refreshUniverseSymbols(true);
    await pollUniverseOnce();
    setInterval(() => {
        pollUniverseOnce().catch(() => {});
    }, 4000);
});
