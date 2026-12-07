#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Reduced ("path-pattern") model for f(n,t) as n -> infinity.

Each part X in {A,B,C} has one big class X* of size n - s_X plus s_X small vertices.
Big pattern: A* ~ B*, A* ~ C*, B* !~ C* (complete between adjacent big classes).
Variables: edges among small vertices (tripartite) and small-to-big incidences.
Constraints: no triangle meets a big class; every vertex has degree >= n + t
(written exactly at the t-scale, valid for all n >= max s_X + t).
Objective: number of triangles (all among small vertices).
Any feasible solution blows up to a genuine graph in G_3(n) with delta >= n+t,
so the optimum is an UPPER bound on f(n,t) for all large n.

Usage: reduced.py T SA SB SC [--time SEC] [--show]
"""
import argparse, itertools, json
from ortools.sat.python import cp_model

PARTS = "ABC"

def build(t, s, time_limit, workers=10, show=False):
    m = cp_model.CpModel()
    V = {X: [f"{X}{i}" for i in range(s[X])] for X in PARTS}
    pair = lambda X, Y: tuple(sorted((X, Y)))
    E = {}  # small-small edges
    for X, Y in [("A", "B"), ("A", "C"), ("B", "C")]:
        for u in V[X]:
            for w in V[Y]:
                E[(u, w)] = E[(w, u)] = m.NewBoolVar(f"e_{u}_{w}")
    # small-to-big incidence: inc[u][Y] = u adjacent to big class Y*
    inc = {u: {Y: m.NewBoolVar(f"i_{u}_{Y}") for Y in PARTS if Y != X} for X in PARTS for u in V[X]}
    big_adj = {("A", "B"), ("A", "C")}
    isbigadj = lambda Y, Z: pair(Y, Z) in big_adj
    for X in PARTS:
        Y, Z = [P for P in PARTS if P != X]
        for u in V[X]:
            # (i) two bigs + small: u adjacent to both Y*, Z* with Y*~Z*
            if isbigadj(Y, Z):
                m.AddBoolOr([inc[u][Y].Not(), inc[u][Z].Not()])
            # (ii) big Z* + smalls u (in X), w (in Y): u~w, u~Z*, w~Z*
            for W, Q in [(Y, Z), (Z, Y)]:
                for w in V[W]:
                    m.AddBoolOr([E[(u, w)].Not(), inc[u][Q].Not(), inc[w][Q].Not()])
            # degree of small u: sum_big inc * (n - s_big) + small nbrs >= n + t.
            # Must touch >= 1 big. If it touches both (only possible when Y*!~Z*), degree ~2n: fine.
            m.AddBoolOr([inc[u][Y], inc[u][Z]])
            small = sum(E[(u, w)] for W in (Y, Z) for w in V[W])
            for Q, R in [(Y, Z), (Z, Y)]:
                # if u ~ Q* only: small >= s_Q + t
                only = m.NewBoolVar("")
                m.AddBoolAnd([inc[u][Q], inc[u][R].Not()]).OnlyEnforceIf(only)
                m.AddBoolOr([inc[u][Q].Not(), inc[u][R], only])
                m.Add(small >= s[Q] + t).OnlyEnforceIf(only)
    # degree of big classes. X* gets from big neighbours (n - s_Y) each; non-adjacent big gives 0.
    for X in PARTS:
        Y, Z = [P for P in PARTS if P != X]
        bign = [P for P in (Y, Z) if isbigadj(X, P)]
        if len(bign) >= 2:
            continue  # degree ~2n
        assert len(bign) == 1
        Q = bign[0]
        nbrs = sum(inc[u][X] for P in (Y, Z) for u in V[P])
        m.Add(nbrs >= s[Q] + t)
    tri = []
    for a, b, c in itertools.product(V["A"], V["B"], V["C"]):
        y = m.NewBoolVar("")
        m.Add(y >= E[(a, b)] + E[(a, c)] + E[(b, c)] - 2)
        tri.append(y)
    m.Minimize(sum(tri))
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = time_limit; sv.parameters.num_workers = workers
    st = sv.Solve(m)
    out = dict(t=t, s=s, status=sv.StatusName(st))
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out.update(best=sv.ObjectiveValue(), bound=sv.BestObjectiveBound())
        if show:
            out["inc"] = {u: [Y for Y in inc[u] if sv.Value(inc[u][Y])] for u in inc}
            out["edges"] = sorted({tuple(sorted(k)) for k, v in E.items() if sv.Value(v)})
    return out

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("t", type=int); ap.add_argument("sA", type=int); ap.add_argument("sB", type=int); ap.add_argument("sC", type=int)
    ap.add_argument("--time", type=float, default=60); ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    print(json.dumps(build(a.t, dict(A=a.sA, B=a.sB, C=a.sC), a.time, show=a.show)))
