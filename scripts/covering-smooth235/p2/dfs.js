// Adaptive certificate DFS (lap 10).  Node = (level k, points W_p at level k, families whose depth-k
// class is not yet placed).  Certificate: per-point LP with family caps
//   c_d = [depth-k class of d unplaced] + sum_{j > k, j >= i0(d)} 2^(k-j)
// value >= 1  => no covering extends this node (weighted union bound over unplaced classes).
// Otherwise branch on the placement (child point, residue) of the next unplaced class.
'use strict';
const S = require('./state_search.js');
const { lambda } = require('./lp.js');
const FAMS = [1, 3, 9, 5, 15, 45];
const I0 = { 1: 3, 3: 1, 9: 0, 5: 1, 15: 0, 45: 0 };
const ORDER = (process.argv[2] || '1,3,5,9,15,45').split(',').map(Number);
const MAXK = +(process.argv[3] || 4);
function deepC(d, k) { let s = 0; for (let j = k + 1; j < k + 60; j++) if (j >= I0[d]) s += Math.pow(2, k - j); return s; }
function famsAtLevel(k) { return ORDER.filter(d => k >= I0[d]); }
let nodes = 0, leaves = 0, open = 0; const leafList = []; const memo = new Map(); const stats = {}; const openStates = [];
function key(k, T, rem) { return k + '|' + rem.join(',') + '|' + S.canon(T).join(','); }
function lpVal(k, T, rem) {
  const caps = FAMS.map(d => (rem.includes(d) ? 1 : 0) + deepC(d, k));
  return lambda(T, caps.map(c => 1 / c));
}
function node(k, T, rem) {
  if (T.length === 0) { console.log('EMPTY STATE REACHED at level', k); open++; return false; }
  const kk = key(k, T, rem); if (memo.has(kk)) return memo.get(kk);
  nodes++; stats[k] = (stats[k] || 0) + 1;
  if (nodes % 1000 === 0) console.error('nodes', nodes, 'leaves', leaves, 'open', open, JSON.stringify(stats));
  const caps = FAMS.map(d => (rem.includes(d) ? 1 : 0) + deepC(d, k));
  const sol = lambda(T, caps.map(c => 1 / c), true); const v = sol.val;
  let res;
  if (v >= 1 - 1e-9) { leaves++; res = true; leafList.push({ k, rem, T, y: Array.from(sol.x.slice(0, sol.cells.length)), cells: sol.cells }); }
  else if (rem.length === 0) {
    if (k >= MAXK) { open++; openStates.push([k, v, T]); res = false; }
    else { const T2 = T.concat(T.map(p => p.slice())); res = node(k + 1, T2, famsAtLevel(k + 1)); }
  } else {
    const d = rem[0], rem2 = rem.slice(1); res = true; const seen = new Set();
    for (let q = 0; q < T.length; q++) {
      const mk = S.pack(T[q]); if (seen.has(mk)) continue; seen.add(mk);
      for (let rho = 0; rho < d; rho++) {
        const c = S.CLS[d][rho]; let hit = false; for (let u = 0; u < 9; u++) if (T[q][u] & c[u]) { hit = true; break; }
        if (!hit) continue;
        const T2 = T.slice(); T2[q] = T[q].map((x, u) => x & ~c[u]);
        if (!node(k, T2.filter(x => S.pack(x) !== 0), rem2)) res = false;
      }
    }
  }
  memo.set(kk, res); return res;
}
const full = new Array(9).fill(31);
const ok = node(0, [full], famsAtLevel(0));
console.log('ORDER', ORDER.join(','), 'MAXK', MAXK, 'certified:', ok, 'nodes', nodes, 'leaves', leaves, 'open', open, JSON.stringify(stats));
require('fs').writeFileSync('dfs_open.json', JSON.stringify(openStates));
require('fs').writeFileSync('dfs_leaves.json', JSON.stringify(leafList));
