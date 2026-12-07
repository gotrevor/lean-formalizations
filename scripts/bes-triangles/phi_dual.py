#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Print the optimal circulation f (LP dual of phi.py) per arc, with endpoint degrees.
Usage: phi_dual.py JSONFILE LINE   (a phi.py search output line; t and H read from it)"""
import sys, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def duals(H, t):
    nv, arcs, tris = ph.arcs_and_triangles(H)
    nT = len(tris); n = nT + nv
    A = lil_matrix((len(arcs), n))
    for k, T in enumerate(tris):
        for a in T: A[a, k] -= 1
    for a, (u, v) in enumerate(arcs):
        A[a, nT + u] += 1; A[a, nT + v] -= 1
    c = np.concatenate([np.ones(nT), np.zeros(nv)])
    r = linprog(c, A_ub=A.tocsr(), b_ub=-t * np.ones(len(arcs)), bounds=[(0, None)] * nT + [(None, None)] * nv, method="highs")
    return r.fun, -r.ineqlin.marginals, arcs, tris, r.x[nT:]

if __name__ == "__main__":
    obj = json.loads(sys.argv[1]) if sys.argv[1].startswith("{") else None
    H, t = (ph.anti234(), 2) if sys.argv[1] == "anti" else (ph.fx_t2_p3(), 2) if sys.argv[1] == "fx" else None
    val, f, arcs, tris, p = duals(H, t)
    x, y, z = H[:3]; s = [x, y, z]; off = [0, x, x + y]
    part = lambda v: 0 if v < x else 1 if v < x + y else 2
    print("phi", val, "|f|", f.sum(), "max f(T)", max(sum(f[a] for a in T) for T in tris))
    for k, (u, v) in enumerate(arcs):
        if f[k] > 1e-9:
            print(f"  V{part(u)}{u-off[part(u)]} -> V{part(v)}{v-off[part(v)]}  f={f[k]:.4f}  p(u)={p[u]:.3f} p(v)={p[v]:.3f}")
