// Known-answer control for the level-state LP certificate (lap 10).
// HKLT Thm 1.8(viii): a distinct covering with least modulus 6 and L = 2^6 3^3 5 (cells Z/135).
// Every state on the trajectory of an actual covering is finishable, so its LP value MUST be < 1.
// Generic: odd part D, families d | D, least depth i0(d) = min{i : 2^i d >= 6}.
'use strict';
const { simplexMax } = require('./lp.js');
function parse(s) { // "(bits|tdig|f)" LSB-first digits; '*' = empty
  const parts = s.replace(/[()\s]/g, '').split('|').map(x => x === '*' ? '' : x);
  const bits = parts[0], t = parts[1] || '', f = parts.length > 2 ? parts[2] : '';
  let r2 = 0; for (let j = 0; j < bits.length; j++) r2 += (+bits[j]) << j;
  let r3 = 0, p = 1; for (const ch of t) { r3 += (+ch) * p; p *= 3; }
  return { i: bits.length, b: t.length, c: f.length, r2, r3, r5: f.length ? +f : 0 };
}
const viii = ['(110)', '(1110)', '(11110)', '(111111)',
  '(0|2)', '(10|2)', '(101|1)', '(1001|1)', '(10001|1)', '(111110|2)',
  '(*|02)', '(0|01)', '(10|01)', '(101|00)', '(1001|00)', '(10001|00)', '(111110|01)',
  '(*|002)', '(0|001)', '(01|000)', '(001|000)', '(1000|000)', '(10000|001)', '(111110|001)',
  '(0|*|4)', '(00|*|3)', '(000|*|2)', '(1000|*|3)', '(10000|*|4)', process.argv[2] || '(111110|*|4)',
  '(*|1|0)', '(0|1|1)', '(01|1|3)', '(100|1|1)', '(1000|1|2)', '(11111|1|3)', '(111110|1|1)',
  '(*|12|2)', '(0|11|2)', '(01|10|2)', '(001|10|2)', '(11111|11|2)', '(111110|10|2)',
  '(*|000|0)', '(000|000|1)', '(1111|000|1)', '(11111|000|2)', '(111110|000|3)'];
const A = 6, D = 135;
const cls = viii.map(parse).map(q => ({ ...q, d: Math.pow(3, q.b) * Math.pow(5, q.c), m: Math.pow(2, q.i) * Math.pow(3, q.b) * Math.pow(5, q.c) }));
// residue mod d of the odd part: x ≡ r3 (mod 3^b), x ≡ r5 (mod 5^c)
function covers(q, x2, x) { // x2 = x mod 2^A, x = x mod D
  return (x2 % (1 << q.i)) === q.r2 && (x % Math.pow(3, q.b)) === q.r3 && (q.c === 0 || (x % 5) === q.r5);
}
const mods = cls.map(q => q.m); console.log('moduli distinct:', new Set(mods).size === mods.length, 'min', Math.min(...mods), 'count', mods.length);
let unc = 0; for (let x2 = 0; x2 < (1 << A); x2++) for (let x = 0; x < D; x++) if (!cls.some(q => covers(q, x2, x))) unc++;
console.log('uncovered points of Z/2^6 x Z/135:', unc);
// families: d | 135 with i0
const divs = []; for (let d = 1; d <= D; d++) if (D % d === 0) divs.push(d);
const i0 = d => { let i = 0; while ((1 << i) * d < 6) i++; return i; };
function lam(k) {
  // level-k state: points p in Z/2^k, W_p = cells x in Z/D uncovered by classes with depth <= k
  const pts = [];
  for (let p = 0; p < (1 << k); p++) { const W = []; for (let x = 0; x < D; x++) if (!cls.some(q => q.i <= k && (p % (1 << q.i)) === q.r2 && (x % q.d) === ((q.r3 + 0) % 1 === 0 ? oddRes(q) % q.d : 0))) W.push(x); if (W.length) pts.push(W); }
  // LP: y_{p,c} <= ...; weight multiplier wts_d = 1 / c_d, c_d = sum_{j>k, j>=i0(d)} 2^(k-j)
  const cells = []; pts.forEach((W, pi) => W.forEach(x => cells.push([pi, x])));
  const ny = cells.length, nt = divs.length, n = ny + nt; const Arows = [], b = [];
  divs.forEach((d, di) => {
    const cd = i0(d) <= k + 1 ? 1 : Math.pow(2, k - i0(d) + 1);
    pts.forEach((W, pi) => { for (let rho = 0; rho < d; rho++) {
      const row = new Array(n).fill(0); let any = false;
      cells.forEach(([qi, x], j) => { if (qi === pi && x % d === rho) { row[j] = 1; any = true; } });
      if (any) { row[ny + di] = -1 / cd; Arows.push(row); b.push(0); } } });
  });
  const row = new Array(n).fill(0); for (let di = 0; di < nt; di++) row[ny + di] = 1; Arows.push(row); b.push(1);
  const c = new Array(n).fill(0); for (let j = 0; j < ny; j++) c[j] = 1;
  return { N: pts.length, u: ny, val: ny ? simplexMax(Arows, b, c).val : 0 };
}
function oddRes(q) { // CRT residue mod 3^b 5^c
  const m3 = Math.pow(3, q.b), m5 = q.c ? 5 : 1;
  for (let x = 0; x < m3 * m5; x++) if (x % m3 === q.r3 && x % m5 === q.r5) return x;
}
for (let k = 0; k <= A; k++) { const r = lam(k); console.log(`level ${k}: N=${r.N} u=${r.u} lambda=${r.val.toFixed(6)}  ${r.val < 1 - 1e-9 ? 'OK (<1, finishable as required)' : 'CONTROL FAILURE'}`); }

// Intermediate-node control: at level k, place the depth-k classes family by family (ORDER), and
// compute the LP with caps c_d = [depth-k class unplaced] + sum_{j>k, j>=i0(d)} 2^(k-j).
const ORDER = [1, 3, 9, 27, 5, 15, 45, 135];
function lamPartial(k, placedFams) {
  const used = cls.filter(q => q.i < k || (q.i === k && placedFams.includes(q.d)));
  const pts = [];
  for (let p = 0; p < (1 << k); p++) { const W = []; for (let x = 0; x < D; x++) if (!used.some(q => (p % (1 << q.i)) === q.r2 && (x % q.d) === oddRes(q) % q.d)) W.push(x); if (W.length) pts.push(W); }
  const cells = []; pts.forEach((W, pi) => W.forEach(x => cells.push([pi, x])));
  const ny = cells.length, nt = divs.length, n = ny + nt; const Arows = [], b = [];
  divs.forEach((d, di) => {
    let cd = 0; for (let j = k + 1; j < k + 60; j++) if (j >= i0(d)) cd += Math.pow(2, k - j);
    if (k >= i0(d) && !placedFams.includes(d)) cd += 1;
    pts.forEach((W, pi) => { for (let rho = 0; rho < d; rho++) {
      const row = new Array(n).fill(0); let any = false;
      cells.forEach(([qi, x], j) => { if (qi === pi && x % d === rho) { row[j] = 1; any = true; } });
      if (any) { row[ny + di] = -1 / cd; Arows.push(row); b.push(0); } } });
  });
  const row = new Array(n).fill(0); for (let di = 0; di < nt; di++) row[ny + di] = 1; Arows.push(row); b.push(1);
  const c = new Array(n).fill(0); for (let j = 0; j < ny; j++) c[j] = 1;
  return ny ? simplexMax(Arows, b, c).val : 0;
}
let bad = 0, tot = 0;
for (let k = 0; k <= A; k++) {
  const fams = ORDER.filter(d => k >= i0(d)); const vals = [];
  for (let s = 0; s <= fams.length; s++) { const v = lamPartial(k, fams.slice(0, s)); vals.push(v.toFixed(3)); tot++; if (v >= 1 - 1e-9) bad++; }
  console.log(`partial level ${k}: ${vals.join(' ')}`);
}
console.log(`intermediate control: ${tot} nodes, ${bad} wrongly certified (must be 0)`);
