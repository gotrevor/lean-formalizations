// Lap 11: certificate DAG for the Lean level-state game (Problem2GameDefs.lean), mirrored exactly.
// Node = (k, rem, T) with T canonical (empty points dropped, cell symmetry applied, sorted).
// Output dag.json: entries in post-order (children first), each with its certificate:
//   leaf: float LP weights y (rationalized by emit.py), br: one Just per kid, nx: one Just.
// Just = [refLocal, s, r, tau, g]: child C, E = refs[refLocal]; E embeds into img(C) along g.
'use strict';
const fs = require('fs');
const { lambda } = require('./lp.js');
const FAMS = [[0, 0], [1, 0], [2, 0], [0, 1], [1, 1], [2, 1]]; // d = 1, 3, 9, 5, 15, 45
const DOF = f => Math.pow(3, f[0]) * Math.pow(5, f[1]);
const I0 = f => (f[0] === 0 && f[1] === 0) ? 3 : ((f[0] === 1 && f[1] === 0) || (f[0] === 0 && f[1] === 1)) ? 1 : 0;
const famsAt = k => FAMS.filter(f => I0(f) <= k);
const feq = (a, b) => a[0] === b[0] && a[1] === b[1];
const cmask = (f, beta) => f[1] === 0 ? (beta === 0 ? 31 : 0) : (beta < 5 ? (1 << beta) : 0);
function rmPt(f, a, beta, W) { const out = []; for (let u = 0; u < 9; u++) { const x = W[u] || 0; out.push(u % Math.pow(3, f[0]) === a ? (x ^ (x & cmask(f, beta))) : x); } return out; }
function meets(f, a, beta, W) { for (let u = 0; u < 9; u++) if (u % Math.pow(3, f[0]) === a && ((W[u] || 0) & cmask(f, beta)) !== 0) return true; return false; }
const keyPt = W => { let k = 0; for (let u = 0; u < 9; u++) k += (W[u] || 0) * Math.pow(32, u); return k; };
const ptEq = (A, B) => { for (let u = 0; u < 9; u++) if ((A[u] || 0) !== (B[u] || 0)) return false; return true; };
function kids(T, f) {
  const out = [];
  for (let i = 0; i < T.length; i++) {
    let first = true; for (let j = 0; j < i; j++) if (ptEq(T[j], T[i])) { first = false; break; }
    if (!first) continue;
    for (let a = 0; a < Math.pow(3, f[0]); a++) for (let b = 0; b < Math.pow(5, f[1]); b++)
      if (meets(f, a, b, T[i])) out.push(T.map((W, j) => j === i ? rmPt(f, a, b, W) : W));
  }
  return out;
}
const dbl = T => { const o = []; for (const W of T) { o.push(W); o.push(W); } return o; };
// symmetry group: rows S3 wr S3, cols S5
function perms(n) { if (n === 0) return [[]]; const out = []; for (const p of perms(n - 1)) for (let i = 0; i <= p.length; i++) { const q = p.slice(); q.splice(i, 0, n - 1); out.push(q); } return out; }
const S3 = perms(3), S5 = perms(5);
const ROWPERMS = [];
for (const b of S3) for (const w0 of S3) for (const w1 of S3) for (const w2 of S3) {
  const w = [w0, w1, w2]; const s = new Array(9);
  for (let r = 0; r < 3; r++) for (let t = 0; t < 3; t++) s[r + 3 * t] = b[r] + 3 * w[r][t];
  ROWPERMS.push(s);
}
const COLTAB = S5.map(t => { const tab = new Array(32); for (let x = 0; x < 32; x++) { let y = 0; for (let v = 0; v < 5; v++) if (x >> v & 1) y |= 1 << t[v]; tab[x] = y; } return tab; });
const POP = []; for (let x = 0; x < 32; x++) { let c = 0; for (let b = 0; b < 5; b++) if (x >> b & 1) c++; POP.push(c); }
// canonical form of C (drop empty points).  Returns {E, s, r, tau, g}.
function canon(C) {
  const idx = []; C.forEach((W, i) => { if (keyPt(W) !== 0) idx.push(i); });
  const pts = idx.map(i => C[i]);
  const rsig = []; for (let u = 0; u < 9; u++) rsig.push(pts.map(p => POP[p[u] || 0]).sort((x, y) => x - y).join(','));
  const csig = []; for (let v = 0; v < 5; v++) csig.push(pts.map(p => { let c = 0; for (let u = 0; u < 9; u++) if ((p[u] || 0) >> v & 1) c++; return c; }).sort((x, y) => x - y).join(','));
  let bestR = null, rowC = [];
  for (const s of ROWPERMS) { const seq = new Array(9); for (let u = 0; u < 9; u++) seq[s[u]] = rsig[u]; const kk = seq.join('|'); if (bestR === null || kk < bestR) { bestR = kk; rowC = [s]; } else if (kk === bestR) rowC.push(s); }
  let bestC = null, colC = [];
  for (let ti = 0; ti < S5.length; ti++) { const t = S5[ti]; const seq = new Array(5); for (let v = 0; v < 5; v++) seq[t[v]] = csig[v]; const kk = seq.join('|'); if (bestC === null || kk < bestC) { bestC = kk; colC = [ti]; } else if (kk === bestC) colC.push(ti); }
  let best = null;
  for (const s of rowC) for (const ti of colC) {
    const tab = COLTAB[ti];
    const imgs = pts.map(p => { const o = new Array(9).fill(0); for (let u = 0; u < 9; u++) o[s[u]] = tab[p[u] || 0]; return o; });
    const ord = imgs.map((W, j) => j).sort((a, b) => keyPt(imgs[a]) - keyPt(imgs[b]));
    const keys = ord.map(j => keyPt(imgs[j]));
    let less = best === null;
    if (!less) { for (let q = 0; q < keys.length; q++) { if (keys[q] !== best.keys[q]) { less = keys[q] < best.keys[q]; break; } } }
    if (less) best = { keys, s, ti, E: ord.map(j => imgs[j]), g: ord.map(j => idx[j]) };
  }
  const r = new Array(9); for (let u = 0; u < 9; u++) r[best.s[u]] = u;
  return { E: best.E, s: best.s, r, tau: S5[best.ti], g: best.g, keys: best.keys };
}
function tail(k, f) { return Math.pow(2, k + 1 - Math.max(k + 1, I0(f))); }
const entries = []; const memo = new Map();
const LPF = [1, 3, 9, 5, 15, 45]; // lp.js family order
function lpOf(k, T, rem) {
  const caps = FAMS.map(f => (rem.some(g => feq(g, f)) ? 1 : 0) + tail(k, f));
  // lp.js uses FAMS order [1,3,9,5,15,45] = our FAMS order
  return lambda(T, caps.map(c => 1 / c), true);
}
function node(k, rem, E, keys) {
  const mk = k + '|' + rem.map(f => f.join('.')).join(',') + '|' + keys.join(',');
  if (memo.has(mk)) return memo.get(mk);
  if (k > 2) throw new Error('level > 2 reached');
  const sol = lpOf(k, E, rem);
  let cert, refs = [];
  const refOf = (ci) => { let j = refs.indexOf(ci); if (j < 0) { refs.push(ci); j = refs.length - 1; } return j; };
  if (sol.val >= 1 - 1e-9) {
    const y = E.map(() => new Array(45).fill(0));
    sol.cells.forEach(([pi, u, v], q) => { y[pi][u * 5 + v] = Math.max(0, sol.x[q]); });
    cert = { type: 'leaf', y };
  } else if (rem.length > 0) {
    const f = rem[0], rem2 = rem.slice(1);
    const js = [];
    for (const C of kids(E, f)) {
      const cn = canon(C); const ci = node(k, rem2, cn.E, cn.keys);
      js.push([refOf(ci), cn.s, cn.r, cn.tau, cn.g]);
    }
    if (js.length === 0) throw new Error('no kids');
    cert = { type: 'br', js };
  } else {
    const cn = canon(dbl(E)); const ci = node(k + 1, famsAt(k + 1), cn.E, cn.keys);
    cert = { type: 'nx', j: [refOf(ci), cn.s, cn.r, cn.tau, cn.g] };
  }
  const id = entries.length;
  entries.push({ k, rem, T: E, cert, refs });
  memo.set(mk, id);
  if (id % 200 === 0) console.error('entries', id);
  return id;
}
const full = [new Array(9).fill(31)];
const root = node(0, famsAt(0), full, [keyPt(full[0])]);
let nk = 0, nl = 0; for (const e of entries) { if (e.cert.type === 'br') nk += e.cert.js.length; if (e.cert.type === 'leaf') nl++; }
console.log('entries', entries.length, 'root', root, 'leaves', nl, 'kids', nk);
fs.writeFileSync(process.argv[2] || 'dag.json', JSON.stringify(entries));
