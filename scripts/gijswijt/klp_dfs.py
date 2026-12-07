#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""DFS for binary words: every prefix longer than L ends in a square of period <= l (KLP (2,l)),
and no factor has exponent > 3.  Reports the longest word found (capped at N)."""
import sys
import numpy as np
from numba import njit

@njit(cache=True)
def dfs(N, L, l):
    w = np.zeros(N, np.int64); choice = np.zeros(N, np.int64); n = 0; best = 0
    choice[0] = -1
    while True:
        choice[n] += 1
        if choice[n] > 1:
            if n == 0: return best, w
            n -= 1; continue
        w[n] = choice[n]; m = n + 1; ok = True
        for p in range(1, m // 3 + 1):   # exponent > 3 check: suffix of length 3p+1 with period p
            if 3 * p + 1 > m: break
            run = True
            for k in range(2 * p + 1):
                if w[m - 1 - k] != w[m - 1 - k - p]:
                    run = False; break
            if run: ok = False; break
        if ok and m > L:
            sq = False
            for p in range(1, min(l, m // 2) + 1):
                s = True
                for k in range(p):
                    if w[m - 1 - k] != w[m - 1 - k - p]:
                        s = False; break
                if s: sq = True; break
            ok = sq
        if ok:
            if m > best: best = m
            if m == N: return best, w
            n = m; choice[n] = -1
    return best, w

N, L = int(sys.argv[1]), int(sys.argv[2])
for l in map(int, sys.argv[3:]):
    best, w = dfs(N, L, l)
    print("l", l, "longest", best, "".join(map(str, w[:min(best, 80)])), flush=True)
