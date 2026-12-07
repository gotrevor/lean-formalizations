#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Seeded or generated?  For orbits of {2,3} starts of length n with tail >= 36, locate the funnel
word F (the one the orbit dies through) and report how many letters of F lie inside the start
(0 = the orbit generated the whole funnel), per funnel."""
import sys, json
import numpy as np
from collections import Counter, defaultdict
from fuel import run
from midclump import tails

FUN = json.load(open("funnels.json"))
n = int(sys.argv[1])
tl = tails(n)
inside = defaultdict(Counter)
for c in np.nonzero(tl >= 36)[0]:
    s = np.array([2 + ((int(c) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
    end, w, _ = run(s, 400)
    x = "".join(map(str, w[:end]))
    k = next(k for k, F in FUN.items() if k != "U" and x.endswith(F))
    if x.endswith(FUN["U"]): k = "U"
    F = FUN[k]
    inside[k][max(0, n - (len(x) - len(F)))] += 1
for k in sorted(inside):
    C = inside[k]; tot = sum(C.values())
    print(f"{k}: {tot} orbits; fully generated {C[0]}; letters of F inside the start: min {min(C)}, max {max(C)}")
