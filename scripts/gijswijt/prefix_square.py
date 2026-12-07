#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Prefix squares of a prefixed orbit: b V[:2p-1] = (b Z')^2 with Z' = V[:p-1], i.e. the orbit
copies its whole prefix right after a letter b.  For all {2,3} starts of length n, count starts with
such a square for b = 2 and b = 3, split by whether the centre letter V[p-1] is generated
(p - 1 >= n) and by whether the square ends while the orbit is alive."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    res = np.zeros((N, 4), np.int64)   # [b=2 gen, b=2 start, b=3 gen, b=3 start]
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, V = run_clsw(s, 600)
        for p in range(2, (end + 1) // 2 + 1):
            if 2 * p - 1 > end: break
            b = V[p - 1]
            if b != 2 and b != 3: continue
            ok = True
            for i in range(p - 1):
                if V[p + i] != V[i]: ok = False; break
            if ok:
                col = (0 if b == 2 else 2) + (0 if p - 1 >= n else 1)
                res[code, col] = 1
    return res

if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = sweep(n).sum(axis=0)
        print(f"n={n}: b=2 centre generated {r[0]}, in start {r[1]}; b=3 centre generated {r[2]}, in start {r[3]}", flush=True)
