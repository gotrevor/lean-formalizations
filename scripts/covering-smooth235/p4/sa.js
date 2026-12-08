// HKLT Problem 4 probe: search for a system with covered density D > B, where
// B = S1 - sum_{coprime pairs} 1/(m m') + sum_{pairwise coprime triples} 1/(m m' m'').
// Moduli = divisors of N (> 1), distinct.  Simulated annealing on (subset, residues), objective D - B.
'use strict';
const N = +process.argv[2] || 840, ITERS = +process.argv[3] || 200000, SEED = +process.argv[4] || 1;
let s = SEED; const rnd = () => (s = (s * 1103515245 + 12345) % 2147483648) / 2147483648;
const gcd = (a, b) => b ? gcd(b, a % b) : a;
const divs = []; for (let d = 2; d <= N; d++) if (N % d === 0) divs.push(d);
const n = divs.length;
const cop = divs.map(a => divs.map(b => gcd(a, b) === 1));
// state
const on = new Array(n).fill(false), res = new Array(n).fill(0);
const cnt = new Int32Array(N);
function applyCls(i, sgn) { const m = divs[i]; for (let x = res[i]; x < N; x += m) cnt[x] += sgn; }
let covered = 0;
function recount() { covered = 0; for (let x = 0; x < N; x++) if (cnt[x] > 0) covered++; }
function Bval() {
  const idx = []; for (let i = 0; i < n; i++) if (on[i]) idx.push(i);
  let b = 0;
  for (const i of idx) b += 1 / divs[i];
  for (let a = 0; a < idx.length; a++) for (let c = a + 1; c < idx.length; c++) if (cop[idx[a]][idx[c]]) {
    b -= 1 / (divs[idx[a]] * divs[idx[c]]);
    for (let e = c + 1; e < idx.length; e++) if (cop[idx[a]][idx[e]] && cop[idx[c]][idx[e]]) b += 1 / (divs[idx[a]] * divs[idx[c]] * divs[idx[e]]);
  }
  return b;
}
function obj() { return covered / N - Bval(); }
let cur = obj(), best = cur, bestDesc = '';
for (let it = 0; it < ITERS; it++) {
  const T = 0.02 * (1 - it / ITERS) + 1e-5;
  const i = Math.floor(rnd() * n);
  const old = { on: on[i], res: res[i] };
  // move: toggle or re-residue
  if (on[i]) applyCls(i, -1);
  if (!on[i]) { on[i] = true; res[i] = Math.floor(rnd() * divs[i]); }
  else if (rnd() < 0.5) on[i] = false; else res[i] = Math.floor(rnd() * divs[i]);
  if (on[i]) applyCls(i, 1);
  recount();
  const nv = obj();
  if (nv >= cur || rnd() < Math.exp((nv - cur) / T)) { cur = nv; }
  else { if (on[i]) applyCls(i, -1); on[i] = old.on; res[i] = old.res; if (on[i]) applyCls(i, 1); recount(); }
  if (cur > best) { best = cur; bestDesc = divs.map((d, j) => on[j] ? res[j] + '/' + d : null).filter(x => x).join(' '); }
}
console.log('N', N, 'best D-B', best.toFixed(6));
console.log(bestDesc);
