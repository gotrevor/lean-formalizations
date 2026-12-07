#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Continuous (t -> infinity) cluster problem, as a k-class graphon search.

Scale t = 1.  Each part V0, V1, V2 is split into k classes of weight w >= 0, and each pair of
classes in consecutive parts carries a density A in [0, 1] (a quasi-random bipartite piece, so
degrees are exact and triangle density is the product).  Every feasible point is a valid
asymptotic construction: blow up by t, make each piece quasi-random, and the cluster has
value * t^3 + o(t^3) triangles; glue gives f(n,t) <= 2 value t^3 + o(t^3).

Cyclic cluster V0 -> V1 -> V2 -> V0: a vertex of V_i needs degree >= |V_{i+1}| + 1.
  dir:  |V1| >= |V0| + 1   (the orientation that glues; c_dir)
  anti: |V0| >= |V1| + 1   (the known-false sibling; reaches 1.5 at k = 1)
Fang-Xu at k = 1: w = (phi, phi+1, 1), A01 = A20 = 1, A12 = 1/(phi+1), value phi.

Usage: continuous.py K {dir,anti} [--starts N] [--seed S] [--show]
"""
import argparse, json, math
import numpy as np
from scipy.optimize import minimize

def unpack(v, k):
    w = v[:3 * k].reshape(3, k)
    A = v[3 * k:].reshape(3, k, k)  # A[0][i,j]: V0_i-V1_j ; A[1][j,l]: V1_j-V2_l ; A[2][l,i]: V2_l-V0_i
    return w, A

def value(v, k):
    w, A = unpack(v, k)
    return float(np.einsum("i,j,l,ij,jl,li->", w[0], w[1], w[2], A[0], A[1], A[2]))

def cons(v, k, mode):
    w, A = unpack(v, k)
    W = w.sum(axis=1)
    c0 = A[0] @ w[1] + A[2].T @ w[2] - W[1] - 1
    c1 = A[0].T @ w[0] + A[1] @ w[2] - W[2] - 1
    c2 = A[2] @ w[0] + A[1].T @ w[1] - W[0] - 1
    o = W[1] - W[0] - 1 if mode == "dir" else W[0] - W[1] - 1
    return np.concatenate([c0, c1, c2, [o]])

def run(k, mode, starts, seed, wmax=6.0):
    rng = np.random.default_rng(seed)
    n = 3 * k + 3 * k * k
    bounds = [(0, wmax)] * (3 * k) + [(0, 1)] * (3 * k * k)
    best = None
    for _ in range(starts):
        x0 = np.concatenate([rng.uniform(0.2, 3.5, 3 * k), rng.uniform(0, 1, 3 * k * k)])
        r = minimize(value, x0, args=(k,), method="SLSQP", bounds=bounds,
                     constraints=[dict(type="ineq", fun=cons, args=(k, mode))],
                     options=dict(maxiter=500, ftol=1e-10))
        if not r.success or cons(r.x, k, mode).min() < -1e-7:
            continue
        if best is None or r.fun < best.fun:
            best = r
    return best

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("k", type=int); ap.add_argument("mode", choices=["dir", "anti"])
    ap.add_argument("--starts", type=int, default=200); ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    b = run(a.k, a.mode, a.starts, a.seed)
    out = dict(k=a.k, mode=a.mode, starts=a.starts, seed=a.seed, best=None if b is None else b.fun,
               phi=(1 + math.sqrt(5)) / 2)
    if b is not None and a.show:
        w, A = unpack(b.x, a.k)
        out["w"] = np.round(w, 4).tolist(); out["A"] = np.round(A, 4).tolist()
    print(json.dumps(out))
