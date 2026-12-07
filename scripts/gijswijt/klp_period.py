#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""For the abc morphic witness: per prefix past L, the SHORTEST period of a square suffix.
Karhumaki-Lepisto-Plandowski (JCTA 2002): (2,l)-repetitive = long prefixes end in v^s, |v|<=l, s>=2;
(2,4) forces ultimate periodicity, aperiodic (2,5) words exist.  Is our witness (2,l) for small l?"""
import sys
import numpy as np
from numba import njit
from abc_morph import fixed, CODE

@njit(cache=True)
def shortest(w, N, L):
    hist = np.zeros(N + 1, np.int64); worst = 0; worst_at = 0
    for n in range(L + 1, N + 1):
        best = 0
        for p in range(1, n // 2 + 1):
            ok = True
            for k in range(p):
                if w[n - 1 - k] != w[n - 1 - k - p]:
                    ok = False; break
            if ok:
                best = p; break
        hist[best] += 1
        if best > worst:
            worst = best; worst_at = n
    return hist, worst, worst_at

N = int(sys.argv[1]); L = int(sys.argv[2])
fp = fixed({0: (0, 1, 2, 0), 1: (0,), 2: (2,)}, N)
bw = np.array([b for c in fp for b in CODE[c]][:N], np.int64)
hist, worst, at = shortest(bw, len(bw), L)
print("len", len(bw), "max shortest square period", worst, "at", at)
print({p: int(hist[p]) for p in range(len(hist)) if hist[p]})
