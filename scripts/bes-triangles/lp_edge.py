#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Edge-type LP lower bound for one cluster cell (t, s0, s1, s2).

Cyclic cluster V0 -> V1 -> V2 -> V0, |V_i| = s_i.  A vertex type is a degree pair (o, io):
out-degree into V_{i+1}, in-degree from V_{i-1}, with o + io >= s_{i+1} + t.  m = s_{i+1} - o.
Variables:
  mu_i(x)      number of V_i vertices of type x
  nu_i(x, y)   number of arcs from type x in V_i to type y in V_{i+1}
  T_i(x, y)    number of (arc, triangle) incidences on those arcs = triangles through them
Valid constraints, every real cluster satisfying them:
  sum_x mu_i(x) = s_i;   sum_y nu_i(x,y) = o(x) mu_i(x);   sum_x nu_i(x,y) = io(y) mu_{i+1}(y)
  (io(x) - m(y))_+ nu_i(x,y) <= T_i(x,y) <= min(io(x), o(y)) nu_i(x,y)   [arc u->v: the common
     neighbours are N_in(u) cap N_out(v) inside V_{i+2}]
  per type y in V_{i+1}: sum_x T_i(x,y) = sum_z T_{i+1}(y,z)   [triangles at those vertices]
  tau = sum T_0 = sum T_1 = sum T_2
Usage: lp_edge.py T S0 S1 S2 [--show]
"""
import sys, json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def solve(t, s, show=False):
    types = []
    for i in range(3):
        nxt, prv = s[(i + 1) % 3], s[(i - 1) % 3]
        types.append([(o, io) for o in range(nxt + 1) for io in range(prv + 1) if o + io >= nxt + t])
    idx = {}
    def var(key):
        if key not in idx: idx[key] = len(idx)
        return idx[key]
    for i in range(3):
        for x in range(len(types[i])): var(("mu", i, x))
    for i in range(3):
        j = (i + 1) % 3
        for x in range(len(types[i])):
            for y in range(len(types[j])):
                var(("nu", i, x, y)); var(("T", i, x, y))
    tau = var(("tau",))
    n = len(idx)
    eqs, beq, ubs = [], [], []
    def row(d): r = {}; [r.__setitem__(k, r.get(k, 0) + v) for k, v in d]; return r
    for i in range(3):
        j = (i + 1) % 3
        eqs.append(row([(idx[("mu", i, x)], 1) for x in range(len(types[i]))])); beq.append(s[i])
        for x, (o, io) in enumerate(types[i]):
            eqs.append(row([(idx[("nu", i, x, y)], 1) for y in range(len(types[j]))] + [(idx[("mu", i, x)], -o)])); beq.append(0)
        for y, (o, io) in enumerate(types[j]):
            eqs.append(row([(idx[("nu", i, x, y)], 1) for x in range(len(types[i]))] + [(idx[("mu", j, y)], -io)])); beq.append(0)
        for x, (ox, iox) in enumerate(types[i]):
            for y, (oy, ioy) in enumerate(types[j]):
                my = s[(j + 1) % 3] - oy
                lo, hi = max(0, iox - my), min(iox, oy)
                T, nu = idx[("T", i, x, y)], idx[("nu", i, x, y)]
                ubs.append(row([(nu, lo), (T, -1)]))      # lo*nu - T <= 0
                ubs.append(row([(T, 1), (nu, -hi)]))      # T - hi*nu <= 0
        eqs.append(row([(idx[("T", i, x, y)], 1) for x in range(len(types[i])) for y in range(len(types[j]))] + [(tau, -1)])); beq.append(0)
    for i in range(3):  # vertex consistency at V_{i+1}
        j, k = (i + 1) % 3, (i + 2) % 3
        for y in range(len(types[j])):
            eqs.append(row([(idx[("T", i, x, y)], 1) for x in range(len(types[i]))] + [(idx[("T", j, y, z)], -1) for z in range(len(types[k]))])); beq.append(0)
    def mat(rs):
        M = lil_matrix((len(rs), n))
        for r_i, r in enumerate(rs):
            for k, v in r.items(): M[r_i, k] = v
        return M.tocsr()
    c = np.zeros(n); c[tau] = 1
    res = linprog(c, A_ub=mat(ubs), b_ub=np.zeros(len(ubs)), A_eq=mat(eqs), b_eq=beq,
                  bounds=[(0, None)] * n, method="highs")
    if res.status != 0:
        return dict(t=t, s=s, status=res.message)
    out = dict(t=t, s=s, lp=round(res.fun, 6))
    if show:
        out["mu"] = [[(types[i][x], round(res.x[idx[("mu", i, x)]], 4)) for x in range(len(types[i])) if res.x[idx[("mu", i, x)]] > 1e-7] for i in range(3)]
    return out

if __name__ == "__main__":
    t, *s = map(int, sys.argv[1:5])
    print(json.dumps(solve(t, s, "--show" in sys.argv)))
