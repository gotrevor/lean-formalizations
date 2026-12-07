#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Replay drift in the lossy-001 ladder.  For each ladder root p at the deepest anchor a, compare
the curling number at each position of copy 1 (a+t) with copy 2 (a+p+t).  The letters agree (it
is a power), but the curls may not.  Drift 2<->3 is invisible to the lossy code (both write 0) and
would break a CNC copy."""
import sys
import numpy as np
from lossy import curl_capped, omega
from chaindepth_lossy import orbit, depth

lam = np.array([0, 0, 0, 0, 1], np.int64); M = 4
n = int(sys.argv[1])
best, arg = omega(n, lam, M, 20000, 2)
s = np.array([(arg >> (n - 1 - i)) & 1 for i in range(n)], np.int64)
w, end = orbit(s, lam, M, 20000)
d, a = depth(w, n, end, M)
ps = []
for m in range(n, end):
    c = curl_capped(w, m, M + 1)
    if not (2 <= c <= M): continue
    for p in range(1, m // c + 1):
        if m - c * p == a and p not in ps and all(w[m-1-i] == w[m-1-i-j*p] for j in range(1, c) for i in range(p)):
            ps.append(p)
for p in ps:
    diff = {}
    for t in range(p):
        if a + p + t >= end: break
        c1 = curl_capped(w, a + t, M + 1) if a + t >= n else -1   # -1: copy-1 position in the start
        c2 = curl_capped(w, a + p + t, M + 1)
        if c1 != c2: diff[(c1, c2)] = diff.get((c1, c2), 0) + 1
    print(f"p={p}: positions {p}, curl drift (copy1->copy2): {diff}")
