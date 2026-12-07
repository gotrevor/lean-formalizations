#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Universal case of the two-class bound: V1 complete to V0 and V2, B = arcs V2 -> V0.

Routing a flow g on B uniformly through V1 (optimal by symmetry of V1) makes the Psi5 dual with
lambda_1 = 0 equal to 3t * G(B), where
    G(B) = max |g|  s.t.  g(zx) + (g_in(x) + g_out(z))/b <= 1 on every arc,  max g_in + max g_out <= b.
Target: G >= t^2/2.  Cluster conditions: d_x = indeg_B(x) >= t, e_z = outdeg_B(z) >= a + t - b.
A shape h gives the scaled feasible g = s*h, value 3t*s*|h|.
Usage: universal_g.py check | search T A B C [--iters N] [--seed S] [--shape NAME]
"""
import sys, json, random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def degs(Bm):
    return Bm.sum(axis=0), Bm.sum(axis=1)          # d_x (cols = A), e_z (rows = C)

def G_lp(Bm, b):
    c_, a_ = Bm.shape; arcs = [(z, x) for z in range(c_) for x in range(a_) if Bm[z, x]]
    na = len(arcs); n = na + 2                     # g, Mx = max g_in, Mz = max g_out
    A = lil_matrix((na + a_ + c_ + 1, n)); r = np.zeros(na + a_ + c_ + 1)
    for k, (z, x) in enumerate(arcs):
        A[k, k] += 1
        for k2, (z2, x2) in enumerate(arcs):
            if x2 == x: A[k, k2] += 1 / b
            if z2 == z: A[k, k2] += 1 / b
        r[k] = 1
    for x in range(a_):
        for k, (z, x2) in enumerate(arcs):
            if x2 == x: A[na + x, k] = 1
        A[na + x, na] = -1
    for z in range(c_):
        for k, (z2, x) in enumerate(arcs):
            if z2 == z: A[na + a_ + z, k] = 1
        A[na + a_ + z, na + 1] = -1
    A[-1, na] = 1; A[-1, na + 1] = 1; r[-1] = b
    res = linprog(-np.concatenate([np.ones(na), [0, 0]]), A_ub=A.tocsr(), b_ub=r, bounds=[(0, None)] * n, method="highs")
    return -res.fun

SHAPES = {
    "uniform": lambda d, e, b: 1.0,
    "harm": lambda d, e, b: 1.0 / (b + d + e),
    "invd": lambda d, e, b: 1.0 / d,
    "inve": lambda d, e, b: 1.0 / e,
    "invde": lambda d, e, b: 1.0 / (d * e),
    "invmax": lambda d, e, b: 1.0 / max(d, e),
}

def G_shape(Bm, b, shape):
    d, e = degs(Bm); h = np.zeros(Bm.shape)
    for z, x in zip(*np.nonzero(Bm)): h[z, x] = SHAPES[shape](d[x], e[z], b)
    hin, hout = h.sum(axis=0), h.sum(axis=1)
    worst = max(h[z, x] + (hin[x] + hout[z]) / b for z, x in zip(*np.nonzero(Bm)))
    s = min(1 / worst, b / (hin.max() + hout.max()))
    return s * h.sum()

def ok(Bm, t, a, b):
    d, e = degs(Bm)
    return d.min() >= t and e.min() >= a + t - b

def search(t, a, b, c, iters, seed, shape):
    rng = random.Random(seed); Bm = np.ones((c, a), dtype=int)
    f = (lambda B: G_shape(B, b, shape)) if shape else (lambda B: G_lp(B, b))
    cur = best = f(Bm); bestB = Bm.copy()
    for it in range(iters):
        z, x = rng.randrange(c), rng.randrange(a); Bm[z, x] ^= 1
        if not ok(Bm, t, a, b): Bm[z, x] ^= 1; continue
        v = f(Bm); temp = max(0.01, 0.5 * (1 - it / iters))
        if v <= cur or rng.random() < np.exp((cur - v) / temp):
            cur = v
            if v < best - 1e-9: best = v; bestB = Bm.copy()
        else: Bm[z, x] ^= 1
    return best, bestB

if __name__ == "__main__":
    if sys.argv[1] == "check":
        K = np.ones((4, 2), dtype=int)                 # K(2,2,4): hand value |g| = 2 = t^2/2 at t = 2
        print(json.dumps(dict(lp=G_lp(K, 2), uniform=G_shape(K, 2, "uniform"))))
    else:
        t, a, b, c = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 1500
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        shape = sys.argv[sys.argv.index("--shape") + 1] if "--shape" in sys.argv else None
        best, Bm = search(t, a, b, c, iters, seed, shape)
        lp = G_lp(Bm, b)
        print(json.dumps(dict(t=t, abc=[a, b, c], shape=shape, val=round(best, 4), lp=round(lp, 4), target=t * t / 2,
                              ratio=round(best / (t * t / 2), 4), B=Bm.tolist())))
