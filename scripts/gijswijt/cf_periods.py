#!/usr/bin/env -S uv run --quiet python3
"""For extremal cube-free square-ending words (DFS longest), print per position n > L the set of
periods of square suffixes, and the run (period, start, length) they belong to."""
import sys
from relax_frac import search
from fractions import Fraction
import os
os.environ["STRICT"] = "0"

def sq_periods(w, n):
    out = []
    for p in range(1, n // 2 + 1):
        if w[n-2*p:n-p] == w[n-p:n]: out.append(p)
    return out

k, L = int(sys.argv[1]), int(sys.argv[2])
n, w = search(k, L, Fraction(3), 10000)
print("longest", n, ''.join(map(str, w)))
for m in range(L + 1, n + 1):
    ps = sq_periods(w, m)
    print(m, ps, "  slack(min start of square)", min(m - 2 * p for p in ps))
