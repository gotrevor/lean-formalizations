#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Min number of triangles meeting S = S0 u S1 u S2, where S_i is a set of t vertices of V_i of
largest out-degree (Fang-Xu Section 4), over clusters of one cell.  Compares with fxMin.
Usage: meetS.py T X Y Z [--any] [--time SEC]"""
import argparse, itertools, json
from ortools.sat.python import cp_model
ap = argparse.ArgumentParser()
for k in "txyz": ap.add_argument(k, type=int)
ap.add_argument("--any", action="store_true"); ap.add_argument("--show", action="store_true"); ap.add_argument("--time", type=float, default=60)
a = ap.parse_args(); t, s = a.t, [a.x, a.y, a.z]
m = cp_model.CpModel()
E = [[[m.NewBoolVar("") for _ in range(s[(i + 1) % 3])] for _ in range(s[i])] for i in range(3)]  # E[i][u][v]: V_i u -> V_{i+1} v
def o(i, u): return sum(E[i][u])
def io(i, u): j = (i - 1) % 3; return sum(E[j][w][u] for w in range(s[j]))
for i in range(3):
    for u in range(s[i]):
        m.Add(o(i, u) + io(i, u) >= s[(i + 1) % 3] + t)
    for u in range(t):  # S_i = first t vertices, out-degree >= everyone else's
        for w in range(t, s[i]):
            m.Add(o(i, u) >= o(i, w))
    for u in range(t, s[i] - 1):
        m.Add(o(i, u) >= o(i, u + 1))
meet = []
for x, y, z in itertools.product(range(s[0]), range(s[1]), range(s[2])):
    if x < t or y < t or z < t:
        v = m.NewBoolVar(""); m.Add(v >= E[0][x][y] + E[1][y][z] + E[2][z][x] - 2); meet.append(v)
m.Minimize(sum(meet))
sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = a.time; sv.parameters.num_workers = 10
st = sv.Solve(m)
out = {}
if a.show and st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    out = {f"E{i}": ["".join(str(sv.Value(v)) for v in r) for r in E[i]] for i in range(3)}
    out["tau"] = sum(1 for x, y, z in itertools.product(range(s[0]), range(s[1]), range(s[2])) if sv.Value(E[0][x][y]) and sv.Value(E[1][y][z]) and sv.Value(E[2][z][x]))
fx = min(p * max(t * t, (p + t) * (2 * t - p)) for p in range(t, 2 * t + 1))
print(json.dumps(dict(t=t, s=s, status=sv.StatusName(st), meetS=sv.ObjectiveValue(), bound=sv.BestObjectiveBound(), fxMin=fx, t3=t ** 3, **out)))
