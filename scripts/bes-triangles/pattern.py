#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Generic reduced model for f(n,t), n -> infinity, over an arbitrary big pattern.

Big pattern: classes k = (part, alpha_k) with sum alpha = 1 per part, complete/empty adjacency,
triangle-free, every class with big-neighbour weight >= 1.  Big class k has size alpha_k n + g_k
(g_k integer, sum over a part of g_k + s_X = 0).  A vertex (big or small) whose big-neighbour weight
is exactly 1 is TIGHT and needs  sum_{adjacent big l} g_l + #small neighbours >= t;  weight > 1 is free,
weight < 1 is infeasible.  No triangle may meet a big class.  Objective: triangles among small vertices.
Every solution blows up to a genuine graph for all large n, so the optimum is an upper bound on f(n,t).

Usage: pattern.py NAME T SA SB SC [--time SEC] [--show]   (NAME from PATTERNS below, or 'list')
"""
import argparse, itertools, json
from fractions import Fraction as F
from ortools.sat.python import cp_model

H = F(1, 2)
PATTERNS = {
    # A* ~ B*, A* ~ C*  (Fang-Xu skeleton)
    "path": ([("A", 1), ("B", 1), ("C", 1)], [(0, 1), (0, 2)]),
    # C6 blow-up: A1-B1-C1-A2-B2-C2-A1
    "c6": ([("A", H), ("A", H), ("B", H), ("B", H), ("C", H), ("C", H)],
           [(0, 2), (2, 4), (4, 1), (1, 3), (3, 5), (5, 0)]),
}

def weight(classes, adj, k):
    return sum(classes[l][1] for l in range(len(classes)) if (min(k, l), max(k, l)) in adj)

def solve(pattern, t, s, time_limit=60, workers=10, show=False, G=None, r=None, req=None):
    """r: part-size offsets (part X has n - r[X] vertices).  req: if given, a vertex of part X needs
    degree >= |part req[X]| + t (a large cyclic cluster); otherwise degree >= n + t (the BES problem)."""
    r = r or dict(A=0, B=0, C=0)
    need = {X: t - (r[req[X]] if req else 0) for X in "ABC"}
    classes, adj = pattern
    adj = {(min(a, b), max(a, b)) for a, b in adj}
    K = len(classes)
    G = G or 4 * (sum(s.values()) + t)
    m = cp_model.CpModel()
    g = [m.NewIntVar(-G, G, f"g{k}") for k in range(K)]
    for X in "ABC":
        m.Add(sum(g[k] for k in range(K) if classes[k][0] == X) + s[X] == -r[X])
    V = {X: [f"{X}{i}" for i in range(s[X])] for X in "ABC"}
    part = {v: X for X in "ABC" for v in V[X]}
    E = {}
    for X, Y in [("A", "B"), ("A", "C"), ("B", "C")]:
        for u in V[X]:
            for w in V[Y]:
                E[(u, w)] = E[(w, u)] = m.NewBoolVar("")
    inc = {v: {k: m.NewBoolVar("") for k in range(K) if classes[k][0] != part[v]} for v in part}
    # g-contribution of big neighbours: h[v][k] = g_k if inc else 0
    def gsum(v):
        terms = []
        for k, b in inc[v].items():
            h = m.NewIntVar(-G, G, "")
            m.Add(h == g[k]).OnlyEnforceIf(b); m.Add(h == 0).OnlyEnforceIf(b.Not())
            terms.append(h)
        return sum(terms)
    D = 1
    for _, a in classes: D = D * a.denominator // __import__("math").gcd(D, a.denominator)
    for v in part:
        W = sum(int(classes[k][1] * D) * b for k, b in inc[v].items())  # weight * D
        m.Add(W >= D)
        tight = m.NewBoolVar("")
        m.Add(W <= D).OnlyEnforceIf(tight); m.Add(W >= D + 1).OnlyEnforceIf(tight.Not())
        small = sum(E[(v, w)] for w in part if part[w] != part[v])
        m.Add(gsum(v) + small >= need[part[v]]).OnlyEnforceIf(tight)
        # big-big-small triangles
        for k, l in adj:
            if k in inc[v] and l in inc[v]:
                m.AddBoolOr([inc[v][k].Not(), inc[v][l].Not()])
        # big-small-small triangles
        for w in part:
            if part[w] > part[v] and (v, w) in E:
                for k in inc[v]:
                    if k in inc[w]:
                        m.AddBoolOr([E[(v, w)].Not(), inc[v][k].Not(), inc[w][k].Not()])
    for k in range(K):
        wk = weight(classes, adj, k)
        assert wk >= 1, f"class {k} has weight {wk} < 1"
        if wk == 1:
            nb = [l for l in range(K) if (min(k, l), max(k, l)) in adj]
            m.Add(sum(g[l] for l in nb) + sum(inc[v][k] for v in part if k in inc[v]) >= need[classes[k][0]])
    tri = []
    for a, b, c in itertools.product(V["A"], V["B"], V["C"]):
        y = m.NewBoolVar(""); m.Add(y >= E[(a, b)] + E[(a, c)] + E[(b, c)] - 2); tri.append(y)
    m.Minimize(sum(tri))
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = time_limit; sv.parameters.num_workers = workers
    st = sv.Solve(m)
    out = dict(t=t, s=s, status=sv.StatusName(st))
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out.update(best=sv.ObjectiveValue(), bound=sv.BestObjectiveBound())
        if show:
            out["g"] = [sv.Value(x) for x in g]
            out["inc"] = {v: [k for k, b in inc[v].items() if sv.Value(b)] for v in part}
            out["edges"] = sorted({tuple(sorted(k)) for k, x in E.items() if sv.Value(x)})
    return out

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("name"); ap.add_argument("t", type=int, nargs="?"); 
    for X in "ABC": ap.add_argument("s" + X, type=int, nargs="?")
    ap.add_argument("--time", type=float, default=60); ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    if a.name == "list":
        print(list(PATTERNS)); raise SystemExit
    print(json.dumps(solve(PATTERNS[a.name], a.t, dict(A=a.sA, B=a.sB, C=a.sC), a.time, show=a.show)))
