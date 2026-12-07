#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Length of the common final stretch of long CNC orbits, by start length n and tail threshold T.
Prints the longest common suffix (of the orbit words at death) and the number of orbits."""
import sys
import numpy as np
from numba import njit, prange
from fuel import run
from sibling import tail

@njit(parallel=True, cache=True)
def collect(n, T, cap):
    N = 1 << n
    ends = np.zeros(N, np.int64); W = np.zeros((N, 0), np.int64)
    tails = np.zeros(N, np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        tails[code] = tail(s, 0, cap)
    return tails

def word(code, n):
    s = np.array([2 + ((code >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
    end, w, _ = run(s, 400)
    return list(w[:end])

for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    for T in (60, 100):
        t = collect(n, T, 400)
        codes = np.nonzero(t >= T)[0]
        ws = [word(int(c), n) for c in codes[:5000]]
        L = 0
        while all(len(x) > L for x in ws) and len({x[-1 - L] for x in ws}) == 1: L += 1
        print(f"n={n} T={T}: orbits {len(codes)}, common final stretch {L}", flush=True)
    print("   universal tail (T=100):", "".join(map(str, ws[0][-L:])), flush=True)
