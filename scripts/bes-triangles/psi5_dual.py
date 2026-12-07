#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Optimal LP dual of Psi5 (phi.psi4 with all_arcs=True), printed per vertex.

Psi5 = min_p max_i sum_{x in V_i} max(in_x, out_x).  Its dual:
    max t|f|  over circulations f >= 0 with  f(u->v) <= alpha_v + beta_u,
    alpha_x + beta_x <= lambda_{part(x)},  sum_i lambda_i = 1.
Usage:
  psi5_dual.py anti | fx            the named t = 2 controls
  psi5_dual.py search T X Y Z [--iters N] [--seed S]   anneal a Psi5 minimiser, then print its dual
  psi5_dual.py json '<phi.py search line>'
"""
import sys, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def solve(H, t):
    """Returns (value, p, lam, alpha, beta, f, arcs, part)."""
    nv, arcs, _ = ph.arcs_and_triangles(H)
    x0, y0, _ = H[:3]; part = [0 if v < x0 else 1 if v < x0 + y0 else 2 for v in range(nv)]
    na = len(arcs); n = nv + na + nv + 1
    A = lil_matrix((na + 2 * nv + 3, n)); b = np.zeros(na + 2 * nv + 3)
    for k, (u, v) in enumerate(arcs):                      # rows 0..na-1: arc, dual f_k
        A[k, u] = 1; A[k, v] = -1; A[k, nv + k] = -1; b[k] = -t
    for xv in range(nv):                                   # in-row (alpha), out-row (beta)
        for k, (u, v) in enumerate(arcs):
            if v == xv: A[na + xv, nv + k] = 1
            if u == xv: A[na + nv + xv, nv + k] = 1
        A[na + xv, nv + na + xv] = -1; A[na + nv + xv, nv + na + xv] = -1
    for xv in range(nv):                                   # class rows, dual lambda_i
        A[na + 2 * nv + part[xv], nv + na + xv] = 1
    for i in range(3): A[na + 2 * nv + i, n - 1] = -1
    c = np.zeros(n); c[-1] = 1
    r = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=[(None, None)] * nv + [(0, None)] * (na + nv + 1), method="highs")
    m = -r.ineqlin.marginals
    f = m[:na]; alpha = m[na:na + nv]; beta = m[na + nv:na + 2 * nv]; lam = m[na + 2 * nv:]
    return r.fun, r.x[:nv], lam, alpha, beta, f, arcs, part

def report(H, t):
    val, p, lam, alpha, beta, f, arcs, part = solve(H, t)
    nv = len(part); io = [0] * nv; o = [0] * nv; gin = [0.0] * nv
    for k, (u, v) in enumerate(arcs):
        o[u] += 1; io[v] += 1; gin[v] += f[k]
    s = H[:3]; off = [0, s[0], s[0] + s[1]]
    print(f"Psi5 = {val:.4f}  t|f| = {t * f.sum():.4f}  lambda = {np.round(lam, 4).tolist()}  sizes {s}")
    for v in range(nv):
        i = part[v]
        print(f"  V{i}{v - off[i]}: io={io[v]} o={o[v]} need={s[(i + 1) % 3] + t}  p={p[v]:+.3f}  "
              f"alpha={alpha[v]:.4f} beta={beta[v]:.4f} flow={gin[v]:.4f}")
    tight = sum(1 for k, (u, v) in enumerate(arcs) if f[k] > 1e-9 and abs(f[k] - alpha[v] - beta[u]) < 1e-7)
    print(f"  arcs with flow: {sum(f > 1e-9)} of {len(arcs)}, at capacity: {tight}")
    return val

if __name__ == "__main__":
    a = sys.argv[1]
    if a in ("anti", "fx"):
        report(ph.anti234() if a == "anti" else ph.fx_t2_p3(), 2)
    elif a == "json":
        o = json.loads(sys.argv[2]); report(tuple(o["s"]) + tuple(o["H"]), o["t"])
    else:
        t, x, y, z = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 3000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        ph.OBJ = lambda H, t: ph.psi4(H, t, True)
        best, H = ph.search(t, [x, y, z], iters, seed)
        print(json.dumps(dict(t=t, s=[x, y, z], psi5=round(best, 6), H=H[3:])))
        report(H, t)
