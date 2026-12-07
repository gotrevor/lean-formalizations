#!/usr/bin/env -S uv run --quiet --with numpy python3
"""Closed form of the pure one-part deletion strategy (deletion_game.py pure), and its 3/2 inequality.

Deleting all of V_j, one in-degree extreme at a time, guarantees nⱼ·gⱼ triangles, where (uniform slack t)
    gⱼ = min_{t <= M <= n_{j-1}} max( M(2t - M)_+ ,  (n_{j+1} + t - M)_+ (t + M - nⱼ)_+ ).
The step index cancels from the out-arc factor, and the adversary's best in-degree minimum is m = M.
At t = 1 (the bound is homogeneous of degree 3): F(n) = max_j nⱼ gⱼ, claim F >= 3/2 when max - min >= 1.
Usage: pure_bound.py check T N      (integer formula vs deletion_game.pure, uniform slack T, sizes <= N)
       pure_bound.py grid L STEP    (real sizes in [1, L]^3, max - min >= 1: the minimum of F; --small: some part < 2)
"""
import sys, itertools, importlib.util, pathlib
import numpy as np

def g(n, j, t=1.0, Ms=None):
    p, q, r = n[(j - 1) % 3], n[(j + 1) % 3], n[j]
    M = np.linspace(t, p, 4001) if Ms is None else Ms
    A = np.maximum(0, M * (2 * t - M)); B = np.maximum(0, q + t - M) * np.maximum(0, t + M - r)
    return float(np.maximum(A, B).min())

def F(n, t=1.0, integer=False):
    if integer:
        return max(n[j] * g(n, j, t, np.arange(t, n[(j - 1) % 3] + 1)) for j in range(3))
    return max(n[j] * g(n, j, t) for j in range(3))

if __name__ == "__main__":
    if sys.argv[1] == "check":
        spec = importlib.util.spec_from_file_location("dg", pathlib.Path(__file__).with_name("deletion_game.py"))
        dg = importlib.util.module_from_spec(spec); spec.loader.exec_module(dg)
        t, N = int(sys.argv[2]), int(sys.argv[3]); bad = 0
        for n in itertools.product(range(t, N + 1), repeat=3):
            a = F(n, t, integer=True); b = max(dg.pure(n, (t, t, t), j) for j in range(3))
            if abs(a - b) > 1e-9: bad += 1; print("mismatch", n, a, b)
        print("checked", t, N, "mismatches", bad)
    else:
        L, st = float(sys.argv[2]), float(sys.argv[3]); best = (9, None)
        for n in itertools.product(np.arange(1, L + 1e-9, st), repeat=3):
            if max(n) - min(n) < 1 - 1e-9: continue
            if "--small" in sys.argv and min(n) >= 2 - 1e-9: continue
            f = F(n)
            if f < best[0]: best = (f, tuple(round(x, 3) for x in n))
        print("min F", best)
