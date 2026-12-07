#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Recompute CLSW's t(n, i) (number of {2,3} starts of length n with tail i) and, per i, how many
of those orbits end in the funnel U.  Also print the funnel prediction 2^(n-124+i)."""
import sys
import numpy as np
from numba import njit, prange
from fuel import run

U = np.array([int(c) for c in "223232223222322322232223232223222322322232223232223222322322232322232223223222322232322232223223222322232322232223223232223"], np.int64)

@njit(parallel=True, cache=True)
def sweep(n, U):
    N = 1 << n
    tl = np.zeros(N, np.int64); fu = np.zeros(N, np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, w, _ = run(s, 400)
        tl[code] = end - n
        if end >= 123:
            ok = 1
            for i in range(123):
                if w[end - 123 + i] != U[i]: ok = 0; break
            fu[code] = ok
    return tl, fu

n = int(sys.argv[1])
tl, fu = sweep(n, U)
for i in range(int(tl.max()) + 1):
    t = int((tl == i).sum())
    if t == 0: continue
    f = int(((tl == i) & (fu == 1)).sum())
    e = n - 124 + i
    pred = (2 ** e if e >= 0 else (1 if e == -1 else 0)) if i <= 112 else "-"
    print(f"i={i} t={t} funnel={f} pred={pred}")
