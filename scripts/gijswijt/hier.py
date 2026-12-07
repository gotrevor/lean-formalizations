#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Hierarchical funnels?  For {2,3} starts of length n and tail >= T, the longest final stretch
shared by all such orbits."""
import sys
import numpy as np
from numba import njit, prange
from fuel import run
from midclump import tails

n = int(sys.argv[1])
tl = tails(n)
for T in map(int, sys.argv[2:]):
    codes = np.nonzero(tl >= T)[0]
    ws = []
    for c in codes[:20000]:
        s = np.array([2 + ((int(c) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
        end, w, _ = run(s, 400); ws.append("".join(map(str, w[:end])))
    L = 0
    while all(len(x) > L for x in ws) and len({x[-1 - L] for x in ws}) == 1: L += 1
    print(f"n={n} T={T}: {len(codes)} orbits share final stretch {L}; extra before U: {ws[0][-L:-123] if L > 123 else ''}", flush=True)
