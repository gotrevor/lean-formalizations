#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Find two concrete orbits at block boundaries (in the tail) whose block sequences end in 3,3
with block-curl 2 (period 1), whose next blocks differ (a=1 vs a=2)."""
import numpy as np
from sibling import tail
from taillang import orbit
from blockrenorm2 import curl_period
import sys
n = int(sys.argv[1]); found = {}
for code in range(1 << n):
    s = [2 + ((code >> i) & 1) for i in range(n)]
    if tail(np.array(s, np.int64), 0, 400) < 40: continue
    w = s + orbit(s)
    bounds = [i + 1 for i, x in enumerate(w) if x == 3]
    seq = [bounds[j] - bounds[j-1] - 1 for j in range(1, len(bounds))]
    for j in range(2, len(seq)):
        if bounds[j] <= n: continue
        c, p = curl_period(seq, j)
        if c == 2 and p == 1 and seq[j-1] == 3 and seq[j] in (1, 2) and seq[j] not in found:
            # orbit step index at block boundary: prefix length bounds[j] -> steps = bounds[j]-n
            found[seq[j]] = (''.join(map(str, s)), bounds[j] - n, seq[j])
    if len(found) == 2: break
print(found)
