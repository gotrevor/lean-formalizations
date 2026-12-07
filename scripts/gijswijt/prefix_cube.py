#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Does an orbit ever pass through an exact power of its own prefix?  For every {2,3} start T of
length m, find generated steps where V[:k p] = (V[:p])^k exactly (k = 2 or 3, k p > m, alive).
Report, per m, the largest ratio p/m seen for k = 3 and for k = 2 (and counts with p > 2m/3)."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw

@njit(parallel=True, cache=True)
def sweep(m):
    N = 1 << m
    res = np.zeros((N, 4), np.int64)   # best p for k=3, best p for k=2, count k=3 with 3p>2m, unused
    for code in prange(N):
        s = np.zeros(m, np.int64)
        for i in range(m): s[i] = 2 + ((code >> (m - 1 - i)) & 1)
        end, V = run_clsw(s, 600)
        for p in range(1, end // 2 + 1):
            # longest prefix with period p
            j = p
            while j < end and V[j] == V[j - p]: j += 1
            # exact powers V[:k p] for k with k p <= j, k p > m (a generated step)
            if 3 * p <= j and 3 * p > m:
                if p > res[code, 0]: res[code, 0] = p
                if 3 * p > 2 * m: res[code, 2] += 1
            if 2 * p <= j and 2 * p > m:
                if p > res[code, 1]: res[code, 1] = p
    return res

if __name__ == "__main__":
    for m in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = sweep(m)
        i3 = int(np.argmax(r[:, 0])); i2 = int(np.argmax(r[:, 1]))
        f = lambda c: ''.join(str(2 + ((c >> (m - 1 - i)) & 1)) for i in range(m))
        print(f"m={m}: max cube root p={int(r[i3,0])} (p/m={r[i3,0]/m:.2f}, {f(i3)}); "
              f"starts with a cube root p > 2m/3: {int((r[:, 2] > 0).sum())}; max square root p={int(r[i2,1])} ({f(i2)})", flush=True)
