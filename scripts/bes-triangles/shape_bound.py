#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Uniform-budget dual (UniformVertexConjecture) restricted to fixed circulation shapes.

Every vertex has budget alpha_x + beta_x <= 1; arc u -> v has capacity alpha_v + beta_u.  For fixed
circulations f_1..f_K (inside strong components), the LP picks s_k >= 0 and (alpha, beta) to maximise
t * |sum_k s_k f_k| subject to sum_k s_k f_k(uv) <= alpha_v + beta_u.  Target 3 * (3/2) t^3 = 4.5 t^3
(value reported in the same units as sum_x max(in_x, out_x)).
Shapes:  bal  matrix balancing (max-entropy circulation f(uv) = a_u / a_v)
         fwd  forward random walk, f(uv) = pi_u / o_u      bwd  backward walk, f(uv) = pi'_v / io_v
Usage: shape_bound.py SHAPES anti|fx | SHAPES search T X Y Z [--iters N] [--seed S]   (SHAPES e.g. bal,fwd,bwd)
"""
import sys, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)
spec = importlib.util.spec_from_file_location("wb", pathlib.Path(__file__).with_name("walk_bound.py"))
wb = importlib.util.module_from_spec(spec); spec.loader.exec_module(wb)

def components(nv, arcs):
    out = [[] for _ in range(nv)]
    for u, v in arcs: out[u].append(v)
    def reach(s):
        seen = {s}; st = [s]
        while st:
            for w in out[st.pop()]:
                if w not in seen: seen.add(w); st.append(w)
        return seen
    R = [reach(v) for v in range(nv)]
    comp = [-1] * nv; k = 0
    for v in range(nv):
        if comp[v] < 0:
            for w in range(nv):
                if w in R[v] and v in R[w]: comp[w] = k
            k += 1
    return comp

def stationary(P):
    n = P.shape[0]; A = np.vstack([P.T - np.eye(n), np.ones(n)]); b = np.zeros(n + 1); b[-1] = 1
    return np.linalg.lstsq(A, b, rcond=None)[0]

def shape(nv, arcs, kind):
    """Sum over strong components (with >= 1 arc) of the component's normalised circulation."""
    comp = components(nv, arcs); f = np.zeros(len(arcs))
    for c in set(comp):
        idx = [k for k, (u, v) in enumerate(arcs) if comp[u] == c and comp[v] == c]
        if not idx: continue
        vs = sorted({w for k in idx for w in arcs[k]}); loc = {w: i for i, w in enumerate(vs)}; m = len(vs)
        M = np.zeros((m, m))
        for k in idx: M[loc[arcs[k][0]], loc[arcs[k][1]]] = 1
        if kind == "bal":                                   # Osborne iteration: D M D^-1 balanced
            a = np.ones(m)
            for _ in range(20000):
                F = M * a[:, None] / a[None, :]
                r, cs = F.sum(axis=1), F.sum(axis=0)
                if np.abs(r - cs).max() < 1e-12 * F.sum(): break
                a *= (cs / r) ** 0.25                   # damped simultaneous Osborne step
            F = M * a[:, None] / a[None, :]
        elif kind == "fwd":
            P = M / M.sum(axis=1, keepdims=True); pi = stationary(P); F = P * pi[:, None]
        else:
            Q = (M / M.sum(axis=0, keepdims=True)).T; pi = stationary(Q); F = (Q * pi[:, None]).T
        F = F / F.sum()
        for k in idx: f[k] = F[loc[arcs[k][0]], loc[arcs[k][1]]]
    return f

def bound(H, t, kinds):
    nv, arcs, _ = ph.arcs_and_triangles(H)
    fs = [shape(nv, arcs, k) for k in kinds]; K = len(fs); na = len(arcs)
    n = K + 2 * nv                                         # s_k, alpha, beta
    A = lil_matrix((na + nv, n)); b = np.zeros(na + nv)
    for e, (u, v) in enumerate(arcs):
        for k in range(K): A[e, k] = fs[k][e]
        A[e, K + v] = -1; A[e, K + nv + u] = -1
    for x in range(nv):
        A[na + x, K + x] = 1; A[na + x, K + nv + x] = 1; b[na + x] = 1
    c = np.zeros(n); c[:K] = -t * np.array([f.sum() for f in fs])
    r = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=[(0, None)] * n, method="highs")
    return -r.fun

if __name__ == "__main__":
    kinds = sys.argv[1].split(","); a = sys.argv[2]
    if a in ("anti", "fx"):
        H = ph.anti234() if a == "anti" else ph.fx_t2_p3()
        print(json.dumps(dict(kinds=kinds, bound=bound(H, 2, kinds), uniform=3 * ph.psi4(H, 2, True, mean=True), target=36)))
    else:
        t, x, y, z = map(int, sys.argv[3:7])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 1500
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        ph.OBJ = lambda H, t: bound(H, t, kinds)
        best, H = ph.search(t, [x, y, z], iters, seed)
        HH = [x, y, z] + H[3:]
        print(json.dumps(dict(kinds=kinds, t=t, s=[x, y, z], bound=round(best, 4), target=4.5 * t**3,
                              uniform=round(3 * ph.psi4(HH, t, True, mean=True), 4), H=H[3:])))
