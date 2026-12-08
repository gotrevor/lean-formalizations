// Concrete canonical DFS (BoxCheck-style candidate rule, no memo) with LP-certificate leaves.
// Shallow moduli in placement order; a node is certified if the conditioned LP value >= 1.
'use strict';
const { lambda } = require('./lp.js');
const fs = require('fs');
const FAMS = [1, 3, 9, 5, 15, 45];
const I0 = { 1: 3, 3: 1, 9: 0, 5: 1, 15: 0, 45: 0 };
const SH = { 1: [0, 0], 3: [1, 0], 9: [2, 0], 5: [0, 1], 15: [1, 1], 45: [2, 1] }; // (b, c) per family
const ORDERS = { 0: [9, 15, 45], 1: [3, 5, 9, 15, 45], 2: [3, 5, 9, 15, 45] };
const LEVELS = [];
for (let k = 0; k <= 2; k++) for (const d of (process.argv[2] ? process.argv[2].split(',').map(Number) : [3, 5, 9, 15, 45])) if (k >= I0[d] && (k > 0 || I0[d] === 0)) LEVELS.push([k, d]);
// box = [digits2 (len i), digits3 (len b), digits5 (len c)]
function isPrefix(p, q) { if (p.length > q.length) return false; for (let j = 0; j < p.length; j++) if (p[j] !== q[j]) return false; return true; }
function touched(P, L) { const s = []; for (const q of L) if (isPrefix(P, q) && q.length > P.length && !s.includes(q[P.length])) s.push(q[P.length]); return s; }
function choices(base, P, L) { const t = touched(P, L); const out = []; for (let d = 0; d < base; d++) if (t.includes(d)) out.push(d); for (let d = 0; d < base; d++) if (!t.includes(d)) { out.push(d); break; } return out; }
function gen(base, L, k, P) { if (k === 0) return [[]]; const out = []; for (const c of choices(base, P, L)) for (const s of gen(base, L, k - 1, P.concat([c]))) out.push([c].concat(s)); return out; }
function cands(i, b, c, placed) {
  const out = [];
  for (const y of gen(2, placed.map(x => x[0]), i, [])) for (const t of gen(3, placed.map(x => x[1]), b, [])) for (const f of gen(5, placed.map(x => x[2]), c, [])) out.push([y, t, f]);
  return out;
}
function digits2(p, k) { const r = []; for (let j = 0; j < k; j++) r.push(p >> j & 1); return r; }
function stateAt(k, placed) { // array of 9-row masks for nonempty points at level k
  const T = [];
  for (let p = 0; p < (1 << k); p++) {
    const d2 = digits2(p, k); const rows = new Array(9).fill(0);
    for (let u = 0; u < 9; u++) for (let v = 0; v < 5; v++) {
      const d3 = [u % 3, Math.floor(u / 3)], d5 = [v];
      const cov = placed.some(B => B[0].length <= k && isPrefix(B[0], d2) && isPrefix(B[1], d3) && isPrefix(B[2], d5));
      if (!cov) rows[u] |= 1 << v;
    }
    if (rows.some(x => x)) T.push(rows);
  }
  return T;
}
function deepC(d, k) { let s = 0; for (let j = k + 1; j < k + 60; j++) if (j >= I0[d]) s += Math.pow(2, k - j); return s; }
let nodes = 0, leaves = 0, open = 0; const lpMemo = new Map(); const leafOut = [];
const S = require('./state_search.js');
function lpAt(k, placedFamsAtK, placed) {
  const T = stateAt(k, placed);
  const caps = FAMS.map(d => ((k >= I0[d] && !placedFamsAtK.includes(d)) ? 1 : 0) + deepC(d, k));
  const key = caps.join(',') + '|' + S.canon(T).join(',');
  if (lpMemo.has(key)) return [lpMemo.get(key), T, caps];
  const v = T.length ? lambda(T, caps.map(c => 1 / c)) : 0; lpMemo.set(key, v); return [v, T, caps];
}
function node(idx, placed) {
  nodes++;
  if (nodes % 5000 === 0) console.error('nodes', nodes, 'leaves', leaves, 'open', open);
  // current level: level of the next box to place (or last level when done)
  const k = idx < LEVELS.length ? LEVELS[idx][0] : 2;
  const famsK = LEVELS.slice(0, idx).filter(x => x[0] === k).map(x => x[1]);
  const [v] = lpAt(k, famsK, placed);
  if (v >= 1 - 1e-9) { leaves++; return true; }
  if (idx >= LEVELS.length) { open++; return false; }
  // at a level boundary also try the certificate at the new level before placing (already done above)
  const [kk, d] = LEVELS[idx]; const [b, c] = SH[d];
  let ok = true;
  for (const B of cands(kk, b, c, placed)) if (!node(idx + 1, placed.concat([B]))) ok = false;
  return ok;
}
const ok = node(0, []);
console.log('LEVELS', JSON.stringify(LEVELS), 'certified', ok, 'nodes', nodes, 'leaves', leaves, 'open', open, 'distinct LPs', lpMemo.size);
