"""Exact check of the DFS leaf certificates (lap 10).  Independent of the JS class tables.
Leaf: level k, unplaced families rem, points W_p (rows u in Z/9, bit v in Z/5; cell x mod 45 with
x = u mod 9, x = v mod 5), weights y_{p,c} >= 0 supported on W_p.
s_d = max_{p, rho} sum_{c in W_p, c = rho mod d} y_{p,c};  caps_d = [d in rem] + 2^(k - J + 1),
J = max(k + 1, i0(d)).  Certificate: sum y >= sum_d caps_d s_d."""
import json, sys
from fractions import Fraction as F
I0 = {1: 3, 3: 1, 9: 0, 5: 1, 15: 0, 45: 0}
cell = {}
for x in range(45): cell[(x % 9, x % 5)] = x
leaves = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'dfs_leaves.json'))
bad, tight, worst = 0, 0, None
for L in leaves:
    k, rem, T = L['k'], L['rem'], L['T']
    W = [{cell[(u, v)] for u in range(9) for v in range(5) if T[p][u] >> v & 1} for p in range(len(T))]
    y = {}
    for (pi, u, v), val in zip(L['cells'], L['y']):
        q = F(val).limit_denominator(10**6)
        if q < 0: q = F(0)
        c = cell[(u, v)]; assert c in W[pi]
        y[(pi, c)] = q
    tot = sum(y.values()); rhs = F(0)
    for d in I0:
        J = max(k + 1, I0[d]); cap = (1 if d in rem else 0) + F(2) ** (k - J + 1)
        s = max(sum(y.get((p, c), 0) for c in W[p] if c % d == rho) for p in range(len(W)) for rho in range(d))
        rhs += cap * s
    if tot <= 0: bad += 1; print("ZERO certificate", k, rem)
    if tot < rhs: bad += 1
    elif tot == rhs: tight += 1
    r = tot / rhs if rhs else None
    if worst is None or (r is not None and r < worst): worst = r
print(f"leaves {len(leaves)}, exact failures {bad}, tight (equality) {tight}, min ratio {worst} = {float(worst) if worst else None}")
