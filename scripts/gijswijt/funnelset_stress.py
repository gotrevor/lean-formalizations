#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Stress the 14 death windows: random {2,3} starts of length n (parallel, seeded), half of them
built in the shape of CLSW's good starts (no 33, no 2222).  Count orbits with tail >= 36 whose final 50 letters
are not among the 14 windows collected from all length-20 starts."""
import sys
import numpy as np
from numba import njit, prange
from fuel import run
from funnelset import finals

@njit(parallel=True, cache=True)
def batch(n, K, seed, cap):
    out = np.zeros((K, 50), np.int64); keep = np.zeros(K, np.int64)
    for t in prange(K):
        np.random.seed(seed + t)
        s = np.zeros(n, np.int64)
        if t % 2 == 0:
            for i in range(n): s[i] = 2 + np.random.randint(0, 2)
        else:
            # good shape built directly (rejection sampling is hopeless past n ~ 30):
            # runs of 1..3 twos separated by single threes
            i = 0
            if np.random.randint(0, 2) == 1:
                s[0] = 3; i = 1
            while i < n:
                r = 1 + np.random.randint(0, 3)
                for _ in range(r):
                    if i < n: s[i] = 2; i += 1
                if i < n: s[i] = 3; i += 1
        end, w, _ = run(s, cap)
        if end - n >= 36:
            keep[t] = 1
            for i in range(50): out[t, i] = w[end - 50 + i]
    return out, keep

if __name__ == "__main__":
    base, bk = finals(20, 36, 50)
    W = set("".join(map(str, r)) for r in np.unique(base[bk == 1], axis=0))
    print("reference windows:", len(W), flush=True)
    K = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        out, keep = batch(n, K, 1000 * n, 600)
        rows = out[keep == 1]
        ws = ["".join(map(str, r)) for r in rows]
        bad = [x for x in ws if x not in W]
        print(f"n={n}: {K} random starts, {len(ws)} with tail >= 36, outside the 14: {len(bad)} ({len(set(bad))} distinct)", flush=True)
        for x in sorted(set(bad))[:3]: print("   ", x)
