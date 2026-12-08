'use strict';
const fs = require('fs');
const { CLS } = require('./state_search.js');
const { lambda } = require('./lp.js');
const FAMS = [1, 3, 9, 5, 15, 45];
const st = JSON.parse(fs.readFileSync('lvl1_states.json'));
const cw = [0.5, 1, 1, 1, 1, 1]; // c_d at level 1
function cnt(p, c) { let s = 0; for (let u = 0; u < 9; u++) { let x = p[u] & c[u]; while (x) { s += x & 1; x >>= 1; } } return s; }
let pass = 0, hist = {}; const fails = [];
for (const T of st) {
  // per-point uniform weights alpha_p; N small: try alpha grid
  const N = T.length; let ok = false;
  const sizes = T.map(p => cnt(p, new Array(9).fill(31)));
  const mx = T.map(p => FAMS.map(d => Math.max(...CLS[d].map(c => cnt(p, c)))));
  const grid = [0, 0.25, 0.5, 0.75, 1, 1.5, 2, 3, 4];
  const tryAlpha = al => { const psi = al.reduce((s, a, i) => s + a * sizes[i], 0); let T2 = 0; FAMS.forEach((d, di) => { T2 += cw[di] * Math.max(...al.map((a, i) => a * mx[i][di])); }); return psi >= T2 - 1e-12; };
  if (N === 1) ok = tryAlpha([1]); else if (N === 2) { for (const g of grid) if (tryAlpha([1, g]) || tryAlpha([g, 1])) { ok = true; break; } }
  if (ok) pass++; else fails.push(T);
}
console.log('states', st.length, 'uniform-per-point certified', pass, 'not', fails.length);
fs.writeFileSync('lvl1_rulefail.json', JSON.stringify(fails));
