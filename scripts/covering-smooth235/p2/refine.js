// Refine uncertified states level by level: a state at level i is certified if its LP value
// (with t_1 weight 1/2^(3-i-... ) see wts) is >= 1.  Uncertified states are expanded one level.
'use strict';
const S = require('./state_search.js');
const { lambda } = require('./lp.js');
const fs = require('fs');
// wts for a state at level i (after level-i ops): family 1 removal cap multiplier.
// never-finish iff Psi_i >= T - t1*(sum over future levels j=i+1..2 where F1 inactive of 2^-(j-i)).
// level 0: T - 3/4 t1 (pass 4); level 1: T - 1/2 t1 (pass 2); level >= 2: T (pass 1).
function wts(i) { return [i === 0 ? 4 : (i === 1 ? 2 : 1), 1, 1, 1, 1, 1]; }
const EPS = 1e-9;
let level = +process.argv[2];
let pool = JSON.parse(fs.readFileSync(process.argv[3])).map(x => typeof x[0] === "number" ? x[1] : x);
const maxLevel = +(process.argv[4] || 8);
while (pool.length && level < maxLevel) {
  const nl = level + 1, fams = S.famsAt(nl);
  let next = pool.map(T => T.concat(T.map(p => p.slice())));
  for (const d of fams) next = S.prune(S.expandFamily(next, d, 0, false));
  const low = []; let minv = Infinity;
  for (const T of next) { const v = lambda(T, wts(nl)); if (v < minv) minv = v; if (v < 1 - EPS) low.push([v, T]); }
  console.log(`level ${nl}: ${next.length} children of ${pool.length} uncertified; min lambda ${minv}; uncertified ${low.length}; empty ${next.some(T => T.length === 0)}`);
  low.sort((a, b) => a[0] - b[0]);
  if (low.length) console.log('  lowest:', low[0][0], JSON.stringify(low[0][1]));
  fs.writeFileSync(`low_level${nl}.json`, JSON.stringify(low));
  pool = low.map(x => x[1]); level = nl;
}
