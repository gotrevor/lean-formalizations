'use strict';
const S = require('./state_search.js');
const { lambda } = require('./lp.js');
const fs = require('fs');
let pool = [[new Array(9).fill(31)]];
for (const d of [9, 15, 45]) pool = S.prune(S.expandFamily(pool, d, 0, false));
pool = pool.map(T => T.concat(T.map(p => p.slice())));
for (const d of [3, 9, 5, 15, 45]) { pool = S.prune(S.expandFamily(pool, d, 0, false)); console.error('fam', d, pool.length); }
console.log('level-1 minimal states', pool.length);
let minv = Infinity, below = 0, t0 = Date.now(); const low = [];
pool.forEach((T, k) => {
  const v = lambda(T, [2, 1, 1, 1, 1, 1]);
  if (v < minv) minv = v;
  if (v < 1 - 1e-9) { below++; low.push([v, T]); }
  if (k % 2000 === 0) console.error(k, 'min so far', minv, 'below1', below, (Date.now() - t0) / 1000 + 's');
});
console.log('min lambda (t1 weight 1/2):', minv, 'states below 1:', below);
low.sort((a, b) => a[0] - b[0]);
fs.writeFileSync('lvl1_low.json', JSON.stringify(low.slice(0, 2000)));
fs.writeFileSync('lvl1_states.json', JSON.stringify(pool));
