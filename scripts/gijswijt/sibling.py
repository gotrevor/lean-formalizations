#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Sibling systems for CNC over {2,3}.  Append f(C) where C is the curling number; the orbit
dies when C = 1 or C >= 4.  f = id is CNC; f = swap exchanges 2 and 3.  For each start length n,
brute-force all 2^n starts and report the maximal tail Omega_f(n) (capped at CAP)."""
import sys
import numpy as np
from numba import njit

CAP = 4000

@njit(cache=True)
def curl_capped(w, n):
    # curling number of w[:n], capped at 4
    best = 1
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n:
            ok = True
            for i in range(p):
                if w[n - (k + 1) * p + i] != w[n - p + i]:
                    ok = False
                    break
            if not ok:
                break
            k += 1
            if k >= 4:
                return 4
        if k > best:
            best = k
    return best

@njit(cache=True)
def tail(start, swap, cap):
    n0 = start.shape[0]
    w = np.zeros(n0 + cap + 1, np.int64)
    w[:n0] = start
    n = n0
    while n - n0 < cap:
        c = curl_capped(w, n)
        if c == 1 or c >= 4:
            return n - n0
        if swap:
            c = 5 - c
        w[n] = c
        n += 1
    return cap

@njit(cache=True)
def omega(n, swap, cap):
    best = 0; arg = 0
    s = np.zeros(n, np.int64)
    for code in range(1 << n):
        for i in range(n):
            s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        t = tail(s, swap, cap)
        if t > best:
            best = t; arg = code
    return best, arg

if __name__ == "__main__":
    swap = int(sys.argv[1]); N = int(sys.argv[2])
    for n in range(1, N + 1):
        b, a = omega(n, swap, CAP)
        print(n, b, format(a, f"0{n}b").replace("0", "2").replace("1", "3"), flush=True)
