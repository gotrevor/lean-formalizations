#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Lossy exponent machines.  Binary words over {0,1}; lam[c] is the letter appended when the
curling number is c (2 <= c <= M); the orbit dies when C = 1 or C > M.  CNC over {2,3} is
M = 3, lam = (0, 1).  Brute-force all 2^n starts; report max tail (capped)."""
import sys
import numpy as np
from numba import njit

@njit(cache=True)
def curl_capped(w, n, cap):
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
            if k >= cap:
                return cap
        if k > best:
            best = k
    return best

@njit(cache=True)
def tail(start, lam, M, cap):
    n0 = start.shape[0]
    w = np.zeros(n0 + cap + 1, np.int64)
    w[:n0] = start
    n = n0
    while n - n0 < cap:
        c = curl_capped(w, n, M + 1)
        if c == 1 or c > M:
            return n - n0
        w[n] = lam[c]
        n += 1
    return cap

@njit(cache=True)
def omega(n, lam, M, cap, K):
    best = 0; arg = 0
    s = np.zeros(n, np.int64)
    for code in range(K ** n):
        for i in range(n):
            s[i] = (code // (K ** (n - 1 - i))) % K
        t = tail(s, lam, M, cap)
        if t > best:
            best = t; arg = code
    return best, arg

if __name__ == "__main__":
    K = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    M = int(sys.argv[1]); lamstr = sys.argv[2]; N = int(sys.argv[3]); cap = int(sys.argv[4])
    lam = np.zeros(M + 2, np.int64)
    for i, ch in enumerate(lamstr):
        lam[2 + i] = int(ch)
    out = []
    for n in range(1, N + 1):
        b, a = omega(n, lam, M, cap, K)
        out.append(b)
    print(f"M={M} lam={lamstr}:", out, np.base_repr(a, K).zfill(N), flush=True)
