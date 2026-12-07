#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Print the root ladder (first m, period p, exponent c per distinct p) at the deepest anchor of
the best lossy-001 orbit from length-n starts."""
import sys
import numpy as np
from lossy import curl_capped, omega
from chaindepth_lossy import orbit, depth

lam = np.array([0, 0, 0, 0, 1], np.int64); M = 4
n = int(sys.argv[1])
best, arg = omega(n, lam, M, 20000, 2)
s = np.array([(arg >> (n - 1 - i)) & 1 for i in range(n)], np.int64)
w, end = orbit(s, lam, M, 20000)
d, at = depth(w, n, end, M)
print("start", "".join(map(str, s)), "tail", end - n, "depth", d, "anchor", at)
seen = {}
for m in range(n, end):
    c = curl_capped(w, m, M + 1)
    if c < 2 or c > M: continue
    for p in range(1, m // c + 1):
        if m - c * p != at: continue
        if all(w[m - 1 - i] == w[m - 1 - i - j * p] for j in range(1, c) for i in range(p)):
            seen.setdefault(p, []).append((m, c))
for p, lst in seen.items():
    print(f"  p={p}: " + " ".join(f"m{m}/k{c}" for m, c in lst))
