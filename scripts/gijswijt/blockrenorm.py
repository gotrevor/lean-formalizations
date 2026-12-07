#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Block renormalization test.  Factor long orbits (start + tail) into blocks 2^a 3; for each tail
block, tabulate (curl of the block sequence so far, a of the next block), and also (curl of the
letter word just before the block starts, a)."""
import sys
from collections import Counter
import numpy as np
from sibling import tail, curl_capped
from taillang import orbit

n, T = map(int, sys.argv[1:3])
tab = Counter(); tab2 = Counter()
for code in range(1 << n):
    s = [2 + ((code >> i) & 1) for i in range(n)]
    if tail(np.array(s, np.int64), 0, 400) < T: continue
    w = s + orbit(s)
    # block boundaries: positions just after each 3
    bounds = [i + 1 for i, x in enumerate(w) if x == 3]
    blocks = []
    for j in range(1, len(bounds)):
        blocks.append((bounds[j - 1], bounds[j] - bounds[j - 1] - 1))  # (start pos, a)
    seq = np.array([a for _, a in blocks], np.int64)
    for j in range(2, len(blocks)):
        pos, a = blocks[j]
        if pos <= n: continue
        c = curl_capped(seq, j)
        tab[(c, a)] += 1
for k in sorted(tab): print("block-curl", k[0], "-> a =", k[1], ":", tab[k])
