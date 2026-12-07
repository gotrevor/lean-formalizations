#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Search f(n,t) upper bounds of the split form G = H1 u G2 (Fang-Xu partition shape).

H1: small FORWARD cluster on (A,B,C) with sizes r (exact, cluster.py, any orientation).
G2: large REVERSE cluster with sizes n - r: a vertex of part X needs |part prev(X)| + t,
    prev(A)=C, prev(B)=A, prev(C)=B; searched with the reduced model over all skeletons.
Complete one-way edges H1 -> G2 (A_1 -> B_2, B_1 -> C_2, C_1 -> A_2) close no triangle, and
supply exactly the degree each side's cluster condition omits, so tau(G) = tau(H1) + tau(G2).

Usage: split.py T RA RB RC [--sA..] [--time SEC]
"""
import argparse, json, importlib.util, pathlib
here = pathlib.Path(__file__).parent
def load(name):
    spec = importlib.util.spec_from_file_location(name, here / f"{name}.py"); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
cl, pt, en = load("cluster"), load("pattern"), load("enum_patterns")
ap = argparse.ArgumentParser(); ap.add_argument("t", type=int)
for X in "ABC": ap.add_argument("r" + X, type=int)
ap.add_argument("--small", type=int, nargs=3, default=[6, 6, 6]); ap.add_argument("--time", type=float, default=30)
a = ap.parse_args()
r = dict(A=a.rA, B=a.rB, C=a.rC)
h1 = cl.solve(a.t, r["A"], r["B"], r["C"], a.time, any_dir=True)
print(json.dumps(dict(H1=h1)), flush=True)
prev = dict(A="C", B="A", C="B")
best = None
for classes, adj in en.patterns():
    g2 = pt.solve((classes, adj), a.t, dict(zip("ABC", a.small)), a.time, r=r, req=prev)
    rec = dict(classes=[f"{X}{w}" for X, w in classes], adj=adj, status=g2["status"], best=g2.get("best"), bound=g2.get("bound"))
    print(json.dumps(rec), flush=True)
    if g2.get("best") is not None and (best is None or g2["best"] < best): best = g2["best"]
print(json.dumps(dict(t=a.t, r=r, H1=h1.get("best"), G2=best, total=(h1.get("best") or 0) + (best if best is not None else float("inf")))))
