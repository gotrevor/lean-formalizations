#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Second fuel candidate: the longest suffix of w[:n] that also occurs earlier (the memory being
replayed).  Report, per LRS value, the largest remaining life over power-start orbits."""
import sys
import numpy as np
from numba import njit
from fuel import run
from sibling import curl_capped

@njit(cache=True)
def lrs(w, n):
    best = 0
    for j in range(n - 1):          # earlier occurrence ending at j (exclusive end j+1 <= n-1)
        l = 0
        while l <= j and w[j - l] == w[n - 1 - l]:
            l += 1
        if l > best: best = l
    return best

@njit(cache=True)
def sweep(m, k, cap, out):
    for code in range(1 << m):
        s = np.zeros(m * k, np.int64)
        for r in range(k):
            for i in range(m):
                s[r * m + i] = 2 + ((code >> (m - 1 - i)) & 1)
        if curl_capped(s, m * k) != k: continue
        end, w, pmax = run(s, cap)
        for n in range(m * k, end):
            L = min(lrs(w, n), 299); R = end - n
            if R > out[L]: out[L] = R

out = np.zeros(300, np.int64)
for m in range(1, int(sys.argv[1]) + 1):
    for k in (2, 3):
        sweep(m, k, 400, out)
print({L: int(out[L]) for L in range(300) if out[L]})
