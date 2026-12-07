#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Targeted ladder search: over all {2,3} starts of length n, the maximum anchor root depth on
orbits with tail >= 40 (counting only events past the start).  Can CNC reach depth 4?"""
import sys
import numpy as np
from numba import njit, prange
from fuel import run
from chaindepth import depth
from sibling import tail

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    out = np.zeros(N, np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n):
            s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        if tail(s, 0, 400) < 40: continue
        end, w, _ = run(s, 400)
        d, _ = depth(w, n, end)
        out[code] = d
    return out

for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    o = sweep(n)
    h = np.bincount(o, minlength=8)
    a = int(o.argmax())
    print(f"n={n} maxdepth={o.max()} start={format(a, f'0{n}b').replace('0','2').replace('1','3')} hist(tail>=40)={dict((i,int(h[i])) for i in range(1,8) if h[i])}", flush=True)
