#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Death contexts: over all {2,3} starts of length n with tail >= T, the last k letters of the
word at death (the prefix with curling number 1 or >= 4)."""
import sys
from collections import Counter
import numpy as np
from sibling import tail, curl_capped
from taillang import orbit

n, T, k = map(int, sys.argv[1:4])
ctx = Counter(); kind = Counter()
for code in range(1 << n):
    s = [2 + ((code >> i) & 1) for i in range(n)]
    if tail(np.array(s, np.int64), 0, 400) < T: continue
    w = s + orbit(s)
    a = np.array(w, np.int64)
    c = curl_capped(a, len(w))
    kind[c] += 1
    ctx[''.join(map(str, w[-k:]))] += 1
print("death curl:", dict(kind))
for x, c in ctx.most_common(15): print(x, c)
print("distinct contexts", len(ctx))
