#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Refine block renormalization at block-curl 2: key = (previous a, shortest block-witness
period p, a of the block p back (the block the square's second half 'replays')) -> next a."""
import sys
from collections import Counter, defaultdict
import numpy as np
from sibling import tail
from taillang import orbit

def curl_period(seq, j):
    best = 1; bp = 0
    for p in range(1, j // 2 + 1):
        k = 1
        while (k + 1) * p <= j and seq[j-(k+1)*p:j-k*p] == seq[j-p:j]:
            k += 1
        if k > best: best, bp = k, p
    return best, bp

if __name__ == "__main__":
    n, T = map(int, sys.argv[1:3])
    tab = defaultdict(Counter)
    for code in range(1 << n):
        s = [2 + ((code >> i) & 1) for i in range(n)]
        if tail(np.array(s, np.int64), 0, 400) < T: continue
        w = s + orbit(s)
        bounds = [i + 1 for i, x in enumerate(w) if x == 3]
        blocks = [(bounds[j-1], bounds[j] - bounds[j-1] - 1) for j in range(1, len(bounds))]
        seq = [a for _, a in blocks]
        for j in range(2, len(blocks)):
            if blocks[j][0] <= n: continue
            c, p = curl_period(seq, j)
            if c != 2: continue
            tab[(seq[j-1], p, seq[j - p])][seq[j]] += 1
    det = sum(1 for k in tab if len(tab[k]) == 1)
    print("keys", len(tab), "deterministic keys", det)
    for k in sorted(tab, key=lambda k: -sum(tab[k].values()))[:25]:
        print(k, dict(tab[k]))
