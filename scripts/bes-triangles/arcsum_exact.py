#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Exact min over clusters of one cell of an arc-sum bound (CP-SAT).
L_i = sum over class-i arcs u -> v of (io(u) - m(v))_+, each a lower bound on tau.
mode max: minimise max_i L_i;  mode sum: minimise L_0 + L_1 + L_2 (compare with 3 tau);
mode tau: minimise tau itself (control, = cluster.py).
Usage: arcsum_exact.py T X Y Z MODE [--time SEC]"""
import argparse, itertools, json
from ortools.sat.python import cp_model
ap = argparse.ArgumentParser()
for k in "txyz": ap.add_argument(k, type=int)
ap.add_argument("mode", choices=["max", "sum", "tau"]); ap.add_argument("--time", type=float, default=60)
a = ap.parse_args(); t = a.t; s = [a.x, a.y, a.z]
m = cp_model.CpModel()
E = [[[m.NewBoolVar("") for _ in range(s[(i + 1) % 3])] for _ in range(s[i])] for i in range(3)]
o = [[sum(E[i][u]) for u in range(s[i])] for i in range(3)]
io = [[sum(E[(i - 1) % 3][w][u] for w in range(s[(i - 1) % 3])) for u in range(s[i])] for i in range(3)]
for i in range(3):
    for u in range(s[i]):
        m.Add(o[i][u] + io[i][u] >= s[(i + 1) % 3] + t)
    for u in range(s[i] - 1):  # symmetry breaking
        m.Add(o[i][u] + io[i][u] >= o[i][u + 1] + io[i][u + 1])
L = []
for i in range(3):
    j = (i + 1) % 3; terms = []
    for u, v in itertools.product(range(s[i]), range(s[j])):
        # (io(u) - m(v))_+ where m(v) = s_{j+1} - o(v)
        val = m.NewIntVar(0, 64, ""); m.AddMaxEquality(val, [0, io[i][u] - (s[(j + 1) % 3] - o[j][v])])
        w = m.NewIntVar(0, 64, ""); m.Add(w == val).OnlyEnforceIf(E[i][u][v]); m.Add(w == 0).OnlyEnforceIf(E[i][u][v].Not())
        terms.append(w)
    Li = m.NewIntVar(0, 10000, ""); m.Add(Li == sum(terms)); L.append(Li)
if a.mode == "max":
    Z = m.NewIntVar(0, 10000, ""); [m.Add(Z >= Li) for Li in L]; m.Minimize(Z)
elif a.mode == "sum":
    m.Minimize(sum(L))
else:
    tri = []
    for x, y, z in itertools.product(range(s[0]), range(s[1]), range(s[2])):
        v = m.NewBoolVar(""); m.Add(v >= E[0][x][y] + E[1][y][z] + E[2][z][x] - 2); tri.append(v)
    m.Minimize(sum(tri))
sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = a.time; sv.parameters.num_workers = 10
st = sv.Solve(m)
print(json.dumps(dict(t=t, s=s, mode=a.mode, status=sv.StatusName(st), best=sv.ObjectiveValue(), bound=sv.BestObjectiveBound(),
                      L=[sv.Value(x) for x in L] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None)))
