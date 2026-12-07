#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Degree-profile LP lower bound for one cluster cell (t, s0, s1, s2).

Cyclic cluster V0 -> V1 -> V2 -> V0, |V_i| = s_i.  Vertex x in V_i has out-degree o(x) into
V_{i+1} and in-degree io(x) from V_{i-1}; the cluster condition is o + io >= s_{i+1} + t.
Variables: mu_i(o, io) >= 0, the number of V_i vertices with that degree pair.

Valid inequalities on tau, each linear in the mu's (cherries at V_i minus non-edges opposite):
  tau >= sum_{x in V_i} o(x) io(x) - sum_{y in V_{i+1}} (s_{i+2} - o(y)) io(y)      ("next side")
  tau >= sum_{x in V_i} o(x) io(x) - sum_{z in V_{i+2}} (s_{i+1} - io(z)) o(z)      ("prev side")
A non-edge y z (y in V_{i+1}, z in V_{i+2}) kills at most min(io(y), o(z)) cherries centred in
V_i, and the sums charge it io(y) [resp. o(z)].  Plus edge consistency
  sum_{V_i} o = sum_{V_{i+1}} io,  sum mu_i = s_i.
Every real cluster gives a feasible point, so the LP optimum is a lower bound for the cell.

Usage: lp_relax.py T S0 S1 S2
"""
import sys, json, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def solve(t, s):
    pairs = []  # (part, o, io)
    for i in range(3):
        nxt, prv = s[(i + 1) % 3], s[(i - 1) % 3]
        for o in range(nxt + 1):
            for io in range(prv + 1):
                if o + io >= nxt + t:
                    pairs.append((i, o, io))
    n = len(pairs) + 1  # last variable is tau
    # inequality rows: bound - tau <= 0
    rows = []
    for i in range(3):
        for side in ("next", "prev"):
            r = np.zeros(n)
            for k, (p, o, io) in enumerate(pairs):
                if p == i:
                    r[k] += o * io
                if side == "next" and p == (i + 1) % 3:
                    r[k] -= (s[(i + 2) % 3] - o) * io
                if side == "prev" and p == (i + 2) % 3:
                    r[k] -= (s[(i + 1) % 3] - io) * o
            r[-1] = -1
            rows.append(r)
    A_ub = np.array(rows); b_ub = np.zeros(len(rows))
    eq = []; beq = []
    for i in range(3):
        r = np.zeros(n)
        for k, (p, o, io) in enumerate(pairs):
            if p == i: r[k] = 1
        eq.append(r); beq.append(s[i])
        r = np.zeros(n)
        for k, (p, o, io) in enumerate(pairs):
            if p == i: r[k] += o
            if p == (i + 1) % 3: r[k] -= io
        eq.append(r); beq.append(0)
    c = np.zeros(n); c[-1] = 1
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=np.array(eq), b_eq=beq,
                  bounds=[(0, None)] * (n - 1) + [(0, None)], method="highs")
    if res.status != 0:
        return dict(t=t, s=s, status=res.message)
    support = [(pairs[k], round(res.x[k], 4)) for k in range(n - 1) if res.x[k] > 1e-7]
    return dict(t=t, s=s, lp=res.fun, support=support)

if __name__ == "__main__":
    t, *s = map(int, sys.argv[1:5])
    print(json.dumps(solve(t, s)))
