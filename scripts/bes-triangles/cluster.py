#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Cluster problem g(t) (the path-pattern reduction of f(n,t), n -> infinity: f <= 2 g).

Tripartite X, Y, Z with |X|=x, |Y|=y, |Z|=z, y >= x + t.
deg(v in X) >= y + t,  deg(v in Y) >= z + t,  deg(v in Z) >= x + t.  Minimise triangles.
Fang-Xu cluster: x=p, y=p+t, z=t, X complete to Y u Z, H between Y and Z: p*max(t^2,(p+t)(2t-p)).

Usage: cluster.py T X Y Z [--time SEC] [--show]
"""
import argparse, itertools, json
from ortools.sat.python import cp_model

def solve(t, x, y, z, time_limit=60, workers=10, show=False, any_dir=False):
    """any_dir=False: require y >= x + t (the orientation the path-pattern gluing needs).
    any_dir=True: require only Fang-Xu's t-unbalance, max - min >= t."""
    if (not any_dir and y < x + t) or (any_dir and max(x, y, z) - min(x, y, z) < t):
        return dict(t=t, x=x, y=y, z=z, status="INFEASIBLE_SIZES")
    m = cp_model.CpModel()
    XY = [[m.NewBoolVar("") for _ in range(y)] for _ in range(x)]
    XZ = [[m.NewBoolVar("") for _ in range(z)] for _ in range(x)]
    YZ = [[m.NewBoolVar("") for _ in range(z)] for _ in range(y)]
    for i in range(x):
        m.Add(sum(XY[i]) + sum(XZ[i]) >= y + t)
    for j in range(y):
        m.Add(sum(XY[i][j] for i in range(x)) + sum(YZ[j]) >= z + t)
    for k in range(z):
        m.Add(sum(XZ[i][k] for i in range(x)) + sum(YZ[j][k] for j in range(y)) >= x + t)
    tri = []
    for i, j, k in itertools.product(range(x), range(y), range(z)):
        v = m.NewBoolVar(""); m.Add(v >= XY[i][j] + XZ[i][k] + YZ[j][k] - 2); tri.append(v)
    # symmetry breaking: rows of XY lexicographically-ish via degree order
    for i in range(x - 1):
        m.Add(sum(XY[i]) + sum(XZ[i]) >= sum(XY[i + 1]) + sum(XZ[i + 1]))
    m.Minimize(sum(tri))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = time_limit; s.parameters.num_workers = workers
    st = s.Solve(m)
    out = dict(t=t, x=x, y=y, z=z, status=s.StatusName(st))
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out.update(best=s.ObjectiveValue(), bound=s.BestObjectiveBound())
        if show:
            out["XY"] = ["".join(str(s.Value(v)) for v in r) for r in XY]
            out["XZ"] = ["".join(str(s.Value(v)) for v in r) for r in XZ]
            out["YZ"] = ["".join(str(s.Value(v)) for v in r) for r in YZ]
    return out

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    for k in "txyz": ap.add_argument(k, type=int)
    ap.add_argument("--time", type=float, default=60); ap.add_argument("--show", action="store_true")
    ap.add_argument("--any", action="store_true", help="allow any t-unbalanced sizes")
    a = ap.parse_args()
    print(json.dumps(solve(a.t, a.x, a.y, a.z, a.time, show=a.show, any_dir=a.any)))
