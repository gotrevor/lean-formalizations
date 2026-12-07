#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Verify abc-morphism candidates at length N: square-ending past L, exponent <= 3; also report
the max exponent attained and the last prefix length lacking a square."""
import sys, ast
import numpy as np
from numba import njit
from abc_morph import fixed, CODE

@njit(cache=True)
def stats(w, N):
    lastbad = 0; emax_num = 1; emax_den = 1
    for n in range(2, N + 1):
        sq = False
        for p in range(1, n // 2 + 1):
            ell = p
            while ell < n and w[n - 1 - ell] == w[n - 1 - ell + p]:
                ell += 1
            if ell * emax_den > emax_num * p:
                emax_num = ell; emax_den = p
            if ell >= 2 * p:
                sq = True
        if not sq:
            lastbad = n
    return lastbad, emax_num, emax_den

N = int(sys.argv[1])
for spec in sys.argv[2:]:
    ia, ib, ic = ast.literal_eval(spec)
    fp = fixed({0: ia, 1: ib, 2: ic}, N)
    bw = np.array([b for c in fp for b in CODE[c]][:N], np.int64)
    lb, a, b = stats(bw, len(bw))
    print(spec, "len", len(bw), "last non-square prefix", lb, "max exponent", f"{a}/{b}", round(a / b, 4), flush=True)
