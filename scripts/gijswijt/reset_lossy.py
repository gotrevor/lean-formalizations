#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Reset sibling for a lossy machine: on death append R and continue.  Prints reset gaps."""
import sys
import numpy as np
from numba import njit
from lossy import curl_capped

@njit(cache=True)
def run(start, R, lam, M, L):
    w = np.zeros(L + R.shape[0] + 1, np.int64)
    n = start.shape[0]; w[:n] = start
    resets = np.zeros(100000, np.int64); nr = 0
    while n < L:
        c = curl_capped(w, n, M + 1)
        if c == 1 or c > M:
            resets[nr] = n; nr += 1
            for i in range(R.shape[0]): w[n + i] = R[i]
            n += R.shape[0]
        else:
            w[n] = lam[c]; n += 1
    return resets[:nr]

M = int(sys.argv[1]); lam = np.zeros(M + 2, np.int64)
for i, ch in enumerate(sys.argv[2]): lam[2 + i] = int(ch)
s = np.array([int(c) for c in sys.argv[3]], np.int64); L = int(sys.argv[4])
r = run(s, s, lam, M, L)
g = np.diff(r)
print("resets", len(r), "first", r[:3])
best = 0
for i, x in enumerate(g):
    if x > best: best = x; print("record gap", int(x), "at", int(r[i]))
