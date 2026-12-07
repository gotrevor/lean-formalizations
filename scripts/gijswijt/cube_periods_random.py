#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Random-start version of cube_periods_far.py: K seeded starts of length n (half uniform, half
built as runs of 1-3 twos between single threes).  Max period of a cube suffix of V[:L], L >= 2n."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw

@njit(parallel=True, cache=True)
def batch(n, K, seed):
    best = np.zeros(K, np.int64)
    for t in prange(K):
        np.random.seed(seed + t)
        s = np.zeros(n, np.int64)
        if t % 2 == 0:
            for i in range(n): s[i] = 2 + np.random.randint(0, 2)
        else:
            i = 0
            if np.random.randint(0, 2) == 1:
                s[0] = 3; i = 1
            while i < n:
                r = 1 + np.random.randint(0, 3)
                for _ in range(r):
                    if i < n: s[i] = 2; i += 1
                if i < n: s[i] = 3; i += 1
        end, V = run_clsw(s, 1200)
        for L in range(2 * n, end + 1):
            for y in range(1, L // 3 + 1):
                ok = True
                for u in range(L - 2 * y, L):
                    if V[u] != V[u - y]: ok = False; break
                if ok and y > best[t]: best[t] = y
    return best

if __name__ == "__main__":
    K = int(sys.argv[1])
    for n in map(int, sys.argv[2:]):
        b = batch(n, K, 7919 * n)
        v, c = np.unique(b, return_counts=True)
        print(f"n={n}: {K} starts, max far-out cube period {int(b.max())}; histogram top {dict(zip(v[-5:].tolist(), c[-5:].tolist()))}", flush=True)
