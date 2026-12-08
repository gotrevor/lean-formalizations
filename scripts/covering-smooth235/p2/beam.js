// Beam search minimizing the per-point fluid LP value lambda (lp.js) along levels.
'use strict';
const { CLS, famsAt, canon, unpack, pack, uOf } = require('./state_search.js');
const { lambda } = require('./lp.js');
const FAMS = [1, 3, 9, 5, 15, 45];
const B = +(process.argv[2] || 30), maxLevel = +(process.argv[3] || 6);
function score(T, remaining) { // intermediate: remaining families count twice
  const w = FAMS.map(d => remaining.includes(d) ? 2 : 1);
  return lambda(T, w);
}
function expand(T, d) {
  const out = []; const seen = new Set(); let any = false;
  for (let q = 0; q < T.length; q++) {
    const mk = pack(T[q]); if (seen.has(mk)) continue; seen.add(mk);
    for (let rho = 0; rho < d; rho++) {
      const c = CLS[d][rho]; let hit = false; for (let u = 0; u < 9; u++) if (T[q][u] & c[u]) { hit = true; break; }
      if (!hit) continue; any = true;
      const T2 = T.slice(); T2[q] = T[q].map((x, u) => x & ~c[u]); out.push(T2.filter(x => pack(x) !== 0));
    }
  }
  if (!any) out.push(T);
  return out;
}
let beam = [[new Array(9).fill(31)]];
for (let i = 0; i <= maxLevel; i++) {
  const fams = famsAt(i);
  let pool = i === 0 ? beam : beam.map(S => S.concat(S.map(p => p.slice())));
  for (let fi = 0; fi < fams.length; fi++) {
    const rem = fams.slice(fi + 1);
    const cand = new Map();
    for (const T of pool) for (const T2 of expand(T, fams[fi])) { const k = canon(T2).join(','); if (!cand.has(k)) cand.set(k, T2); }
    const scored = Array.from(cand.values()).map(T => [score(T, rem), T]);
    scored.sort((a, b) => a[0] - b[0]);
    pool = scored.slice(0, B).map(x => x[1]);
    if (fi === fams.length - 1) {
      console.log(`level ${i}: cand ${cand.size}, best lambda ${scored[0][0].toFixed(6)}, worst kept ${scored[Math.min(B, scored.length) - 1][0].toFixed(6)}, N ${scored[0][1].length}, u ${uOf(scored[0][1])}`);
      if (i >= 3) console.log('   best state rows:', JSON.stringify(scored[0][1]));
    }
  }
  beam = pool;
}
