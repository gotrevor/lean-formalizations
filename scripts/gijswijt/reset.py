#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Reset sibling: run the CNC orbit; at each death (curl 1 or >= 4) append the word R instead and
continue.  Prints the positions of resets and the gaps between them."""
import sys
import numpy as np
from numba import njit

@njit(cache=True)
def curl_capped(w, n):
    best = 1
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n:
            ok = True
            for i in range(p):
                if w[n - (k + 1) * p + i] != w[n - p + i]:
                    ok = False
                    break
            if not ok:
                break
            k += 1
            if k >= 4:
                return 4
        if k > best:
            best = k
    return best

@njit(cache=True)
def run(start, R, L):
    w = np.zeros(L + R.shape[0] + 1, np.int64)
    n = start.shape[0]
    w[:n] = start
    resets = np.zeros(10000, np.int64); nr = 0
    while n < L:
        c = curl_capped(w, n)
        if c == 1 or c >= 4:
            resets[nr] = n; nr += 1
            for i in range(R.shape[0]):
                w[n + i] = R[i]
            n += R.shape[0]
        else:
            w[n] = c; n += 1
    return resets[:nr]

s = np.array([int(c) for c in sys.argv[1]], np.int64)
R = np.array([int(c) for c in sys.argv[2]], np.int64)
L = int(sys.argv[3])
r = run(s, R, L)
print("resets:", len(r))
print("positions:", list(r[:40]))
g = np.diff(r)
print("gaps:", list(g[:60]))
best = 0
for i, x in enumerate(g):
    if x > best:
        best = x; print("new max gap", int(x), "at", int(r[i]))
print("density", round(len(r) / L, 5))
