#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Uniform morphisms on {0..q-1} (length k) with a letter-to-binary coding (each letter to a
block of length c); fixed point from 0; keep if square-ending past L with exponent <= 3 on a
prefix of length N.  q=2, c=1 is a pure binary uniform morphism.  Usage: q k c N L"""
import sys, itertools
import numpy as np
from numba import njit

@njit(cache=True)
def ok(w, N, L):
    for n in range(2, N + 1):
        sq = False
        for p in range(1, n // 2 + 1):
            ell = p
            while ell < n and w[n - 1 - ell] == w[n - 1 - ell + p]:
                ell += 1
            if ell > 3 * p:
                return False
            if ell >= 2 * p:
                sq = True
        if n > L and not sq:
            return False
    return True

def fixedpt(imgs, n):
    w = [0]
    while len(w) < n:
        w = [y for x in w for y in imgs[x]]
    return w[:n]

q, k, c, N, L = map(int, sys.argv[1:6])
words = list(itertools.product(range(q), repeat=k))
codes = list(itertools.product(range(2), repeat=c)) if c > 1 else [(0,), (1,)]
hits = 0
for imgs in itertools.product(*[[w for w in words if (i != 0 or w[0] == 0)] for i in range(q)]):
    fp = fixedpt(imgs, N // max(c, 1) + 2)
    for cod in (itertools.permutations(codes, q) if c > 1 else [tuple((b,) for b in m) for m in itertools.product((0, 1), repeat=q) if 0 in m and 1 in m]):
        bw = np.array([b for x in fp for b in cod[x]][:N], np.int64)
        if len(bw) < N: continue
        if ok(bw, N, L):
            hits += 1
            if hits <= 8: print(imgs, cod, ''.join(map(str, bw[:50])), flush=True)
print("q", q, "k", k, "c", c, "hits", hits)
