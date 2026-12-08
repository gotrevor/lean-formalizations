'use strict';
const S = require('./state_search.js');
const { lambda } = require('./lp.js');
// level-0 states: root minus families 9, 15, 45 (depth-0 classes), all choices, canonical
let pool = [[new Array(9).fill(31)]];
for (const d of [9, 15, 45]) pool = S.prune(S.expandFamily(pool, d, 0, false));
console.log('level-0 minimal states', pool.length);
// thresholds: level j state never finishes if LP with weights w (t_1 weight w1) >= 1
for (const w1 of [1, 2, 4]) {
  const vals = pool.map(T => lambda(T, [w1, 1, 1, 1, 1, 1]));
  console.log('w1 =', w1, 'values', vals.map(x => x.toFixed(4)).join(' '));
}
