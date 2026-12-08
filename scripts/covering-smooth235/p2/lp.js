// Per-point fluid LP for the level-state model (see state_search.js).
// lambda(S) = max sum_{p,c in W_p} y_{p,c}  s.t.  y_p(W_p ∩ cls(d,rho)) <= w_d * t_d... (w_d = 1)
//             sum_d t_d <= 1, y, t >= 0.
// Never-finish certificate: lambda(S) >= 1  (Psi_y' >= 2 Psi_y - sum t_d along the run).
'use strict';
const { CLS } = require('./state_search.js');
const FAMS = [1, 3, 9, 5, 15, 45];

function simplexMax(A, b, c) { // max c.x s.t. A x <= b, x >= 0, b >= 0. Bland's rule. Returns value.
  const m = A.length, n = c.length;
  // tableau rows: m constraints + objective
  const T = []; for (let i = 0; i < m; i++) { const row = new Float64Array(n + m + 1); for (let j = 0; j < n; j++) row[j] = A[i][j]; row[n + i] = 1; row[n + m] = b[i]; T.push(row); }
  const z = new Float64Array(n + m + 1); for (let j = 0; j < n; j++) z[j] = -c[j];
  const basis = []; for (let i = 0; i < m; i++) basis.push(n + i);
  const EPS = 1e-9, PEPS = 1e-9;
  for (let iter = 0; iter < 100000; iter++) {
    let e = -1, r = -1;
    for (let j = 0; j < n + m && r < 0; j++) {
      if (!(z[j] < -EPS)) continue;
      let best = Infinity, rr = -1;
      for (let i = 0; i < m; i++) if (T[i][j] > PEPS) { const q = T[i][n + m] / T[i][j]; if (q < best - 1e-12 || (Math.abs(q - best) <= 1e-12 && basis[i] < basis[rr])) { best = q; rr = i; } }
      if (rr >= 0) { e = j; r = rr; }
      // a column with negative reduced cost and no positive entry: genuinely unbounded only if the
      // reduced cost is clearly negative; our LPs are bounded, so treat it as numerical noise.
    }
    if (e < 0) {
      const x = new Float64Array(n); for (let i = 0; i < m; i++) if (basis[i] < n) x[basis[i]] = T[i][n + m];
      return { val: z[n + m], x, T, basis, n, m };
    }
    const pr = T[r], pv = pr[e]; for (let j = 0; j <= n + m; j++) pr[j] /= pv;
    for (let i = 0; i < m; i++) if (i !== r) { const f = T[i][e]; if (f !== 0) { const row = T[i]; for (let j = 0; j <= n + m; j++) row[j] -= f * pr[j]; } }
    { const f = z[e]; if (f !== 0) for (let j = 0; j <= n + m; j++) z[j] -= f * pr[j]; }
    basis[r] = e;
  }
  throw new Error('simplex iteration limit');
}

// state: array of row arrays (9 x 5-bit).  wts: optional family multipliers (default 1).
function lambda(state, wts, wantSol) {
  const cells = []; // (p, cellIndex)
  const idx = new Map();
  state.forEach((p, pi) => { for (let u = 0; u < 9; u++) for (let v = 0; v < 5; v++) if (p[u] >> v & 1) { idx.set(pi * 64 + u * 5 + v, cells.length); cells.push([pi, u, v]); } });
  const ny = cells.length, n = ny + 6;
  const A = [], b = [];
  FAMS.forEach((d, di) => {
    state.forEach((p, pi) => {
      for (let rho = 0; rho < d; rho++) {
        const c = CLS[d][rho]; const row = new Array(n).fill(0); let any = false;
        for (let u = 0; u < 9; u++) { const x = p[u] & c[u]; if (x) for (let v = 0; v < 5; v++) if (x >> v & 1) { row[idx.get(pi * 64 + u * 5 + v)] = 1; any = true; } }
        if (!any) continue; row[ny + di] = -(wts ? wts[di] : 1); A.push(row); b.push(0);
      }
    });
  });
  const row = new Array(n).fill(0); for (let di = 0; di < 6; di++) row[ny + di] = 1; A.push(row); b.push(1);
  const c = new Array(n).fill(0); for (let j = 0; j < ny; j++) c[j] = 1;
  const res = simplexMax(A, b, c); res.cells = cells; return wantSol ? res : res.val;
}
module.exports = { lambda, simplexMax };
if (require.main === module) {
  // tails control: six tails W_d = cls(d, 0): lambda must be exactly 1
  const tails = FAMS.map(d => CLS[d][0].slice());
  console.log('tails lambda', lambda(tails));
  console.log('one full point lambda', lambda([new Array(9).fill(31)]));
  console.log('six singleton cells lambda', lambda([0,1,2,3,4,5].map(k => { const r = new Array(9).fill(0); r[0] = 1; return r; })));
}
