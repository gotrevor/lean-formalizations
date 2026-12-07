#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Largest period of a cube suffix X^3 of V[:L], over all {2,3} starts of length n and all alive
generated lengths L >= f n (f = 2, 3), and over cubes made entirely of generated letters.  Tests the
bounded-cube statement behind `cnc23_of_boundedCubes`: an immortal {2,3} orbit must end in cubes of
unbounded period, so a uniform bound on far-out cube periods would prove CNC for {2,3} starts."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    res = np.zeros((N, 3), np.int64)   # max period: L >= 2n, L >= 3n, fully generated cube
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, V = run_clsw(s, 600)
        for L in range(n + 1, end + 1):
            for y in range(1, L // 3 + 1):
                ok = True
                for t in range(L - 2 * y, L):
                    if V[t] != V[t - y]: ok = False; break
                if not ok: continue
                if L >= 2 * n and y > res[code, 0]: res[code, 0] = y
                if L >= 3 * n and y > res[code, 1]: res[code, 1] = y
                if L - 3 * y >= n and y > res[code, 2]: res[code, 2] = y
    return res

if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = sweep(n)
        m = r.max(axis=0)
        i2 = int(np.argmax(r[:, 0]))
        f = lambda c: ''.join(str(2 + ((c >> (n - 1 - i)) & 1)) for i in range(n))
        print(f"n={n}: max cube period at L>=2n {m[0]} ({f(i2)}), at L>=3n {m[1]}, fully generated {m[2]}", flush=True)
