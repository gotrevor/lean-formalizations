#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Exact f(n,t) by CP-SAT: min triangles in a tripartite graph with parts of size n and min degree >= n+t.

Usage: exact.py N T [--time SEC] [--workers K] [--show]
Prints the best value, the proven lower bound, and (with --show) the adjacency of the best graph.
"""
import argparse, itertools, json, sys
from ortools.sat.python import cp_model

def solve(n, t, time_limit, workers, hint=None):
    m = cp_model.CpModel()
    P = range(3)
    # x[(p,q)][i][j] for p<q: edge between vertex i of part p and vertex j of part q
    x = {(p, q): [[m.NewBoolVar(f"x{p}{q}_{i}_{j}") for j in range(n)] for i in range(n)]
         for p, q in [(0, 1), (0, 2), (1, 2)]}
    def e(p, i, q, j):
        return x[(p, q)][i][j] if p < q else x[(q, p)][j][i]
    for p in P:
        others = [q for q in P if q != p]
        for i in range(n):
            m.Add(sum(e(p, i, q, j) for q in others for j in range(n)) >= n + t)
    tri = []
    for a, b, c in itertools.product(range(n), repeat=3):
        y = m.NewBoolVar("")
        m.Add(y >= x[(0, 1)][a][b] + x[(0, 2)][a][c] + x[(1, 2)][b][c] - 2)
        tri.append(y)
    # symmetry breaking: within each part, degree sequence nonincreasing
    for p in P:
        others = [q for q in P if q != p]
        degs = [sum(e(p, i, q, j) for q in others for j in range(n)) for i in range(n)]
        for i in range(n - 1):
            m.Add(degs[i] >= degs[i + 1])
    m.Minimize(sum(tri))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_workers = workers
    st = s.Solve(m)
    adj = {f"{p}{q}": [[int(s.Value(v)) for v in row] for row in x[(p, q)]] for (p, q) in x}
    return s.ObjectiveValue(), s.BestObjectiveBound(), s.StatusName(st), adj

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int); ap.add_argument("t", type=int)
    ap.add_argument("--time", type=float, default=60); ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    val, lb, st, adj = solve(a.n, a.t, a.time, a.workers)
    print(json.dumps(dict(n=a.n, t=a.t, best=val, bound=lb, status=st)))
    if a.show:
        for k, M in adj.items():
            print(k); [print("".join(map(str, r))) for r in M]
