#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Junction left-extensions in the lossy-001 ladder.  For each ladder root p_j at anchor a, and
each higher root P, compare how far the period-p_j run reaches left of its start in copy 1 (at a,
left context = pre-anchor) and in copy 2 (at a+P, left context = end of copy 1).  Also list the
copy-2 drift positions (curl differs from copy 1), as offsets from the copy start."""
import sys
import numpy as np
from lossy import curl_capped, omega
from chaindepth_lossy import orbit, depth

lam = np.array([0, 0, 0, 0, 1], np.int64); M = 4
n = int(sys.argv[1])
best, arg = omega(n, lam, M, 20000, 2)
s = np.array([(arg >> (n - 1 - i)) & 1 for i in range(n)], np.int64)
w, end = orbit(s, lam, M, 20000)
_, a = depth(w, n, end, M)
ps = []
for m in range(n, end):
    c = curl_capped(w, m, M + 1)
    if not (2 <= c <= M): continue
    for p in range(1, m // c + 1):
        if m - c * p == a and p not in ps and all(w[m-1-i] == w[m-1-i-j*p] for j in range(1, c) for i in range(p)):
            ps.append(p)

def leftext(start, p):
    r = 0
    while start - 1 - r >= 0 and w[start - 1 - r] == w[start - 1 - r + p]: r += 1
    return r

print("ladder", ps, "anchor", a)
for J, P in enumerate(ps):
    if J == 0: continue
    drift = [t for t in range(P) if a + P + t < end and curl_capped(w, a + t, M + 1) != curl_capped(w, a + P + t, M + 1)]
    exts = [(p, leftext(a, p), leftext(a + P, p)) for p in ps[:J]]
    print(f"P={P}: sub-run left-ext (p, copy1, copy2) {exts}; drift offsets {drift}")
