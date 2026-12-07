#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Power starts.  If CNC fails, some immortal start is an exact power Y^k with curl(Y^k) = k
(Descent.exists_minimal_immortal_event).  Sweep Y in {2,3}^m, k in {2,3}: report the longest
tail and how many power starts there are."""
import sys
import numpy as np
from numba import njit, prange
from sibling import curl_capped, tail

@njit(parallel=True, cache=True)
def sweep(m, k, cap):
    N = 1 << m
    tails = np.full(N, -1, np.int64)
    for code in prange(N):
        s = np.zeros(m * k, np.int64)
        for r in range(k):
            for i in range(m):
                s[r * m + i] = 2 + ((code >> (m - 1 - i)) & 1)
        if curl_capped(s, m * k) == k:
            tails[code] = tail(s, 0, cap)
    return tails

cap = 400
for m in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    for k in (2, 3):
        t = sweep(m, k, cap)
        valid = t >= 0
        b = int(t.max()); a = int(t.argmax())
        y = format(a, f"0{m}b").replace("0", "2").replace("1", "3")
        print(f"m={m} k={k} powerstarts={int(valid.sum())} maxtail={b} total={m*k+b} Y={y}", flush=True)
