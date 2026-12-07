#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""The reduced case of CLSW Conjecture 22: an alive 3-event (L, q, 3) whose start holds two
periods (2q <= n), followed by a 2-event (M, p, 3).  For every such 3-event, list the later exact
powers 2 :: V[:M] = (2 Z')^d (any d >= 2, any curl): the near-misses."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw
from rotten2 import events

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    res = np.zeros((N, 2), np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, V = run_clsw(s, 600)
        e = np.zeros((64, 4), np.int64)
        k = events(V, end, n, 3, e)
        Lmin = -1
        for t in range(k):
            if e[t, 2] == 3 and e[t, 3] == 2 and 2 * e[t, 1] <= n:
                Lmin = e[t, 0]; break
        if Lmin < 0: continue
        res[code, 0] = 1
        f = np.zeros((64, 4), np.int64)
        k2 = events(V, end, n, 2, f)
        for t in range(k2):
            if f[t, 0] > Lmin: res[code, 1] += 1
    return res

if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = sweep(n)
        print(f"n={n}: reduced 3-events {int(r[:, 0].sum())}, with a later 2-power {int((r[:, 1] > 0).sum())}", flush=True)
        for code in np.nonzero(r[:, 1] > 0)[0][:5]:
            s = np.array([2 + ((int(code) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
            end, V = run_clsw(s, 600)
            out = {}
            for a in (2, 3):
                e = np.zeros((64, 4), np.int64); k = events(V, end, n, a, e)
                out[a] = [tuple(int(v) for v in e[i]) for i in range(k)]
            print(f"   S={''.join(map(str, s))} end={end} 3:{out[3]} 2:{out[2]}")
