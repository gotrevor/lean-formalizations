#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Statistical CNC: for each start length n, the fraction of {2,3} starts whose tail is >= t,
for a few t.  If these converge in n to p_t with p_t -> 0, 'almost all starts die fast'."""
import sys
import numpy as np
from numba import njit
from sibling import tail

@njit(cache=True)
def hist(n, cap):
    h = np.zeros(cap + 1, np.int64)
    s = np.zeros(n, np.int64)
    for code in range(1 << n):
        for i in range(n):
            s[i] = 2 + ((code >> i) & 1)
        h[tail(s, 0, cap)] += 1
    return h

ts = [1, 2, 4, 8, 16, 32, 64, 100]
print("n  " + "  ".join(f"P(t>={t})" for t in ts))
for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    h = hist(n, 200)
    tot = h.sum(); surv = np.cumsum(h[::-1])[::-1]
    print(n, "  ".join(f"{surv[t] / tot:.5f}" for t in ts), flush=True)
