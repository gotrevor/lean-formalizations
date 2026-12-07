#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Control for chaindepth.py: anchor root depth on the long-lived lossy-001 sibling (2,3 -> 0,
4 -> 1, death at curl 1 or >= 5).  If depth grows with life there, CNC's depth <= 3 is a lifespan
artifact, not structure."""
import sys
import numpy as np
from numba import njit
from lossy import curl_capped, omega

@njit(cache=True)
def orbit(start, lam, M, cap):
    n0 = start.shape[0]
    w = np.zeros(n0 + cap + 1, np.int64); w[:n0] = start; n = n0
    while n - n0 < cap:
        c = curl_capped(w, n, M + 1)
        if c == 1 or c > M: break
        w[n] = lam[c]; n += 1
    return w, n

@njit(cache=True)
def depth(w, n0, end, M):
    cnt = np.zeros(end + 1, np.int64); lastp = np.zeros(end + 1, np.int64)
    for m in range(n0, end):
        c = curl_capped(w, m, M + 1)
        if c < 2 or c > M: continue
        for p in range(1, m // c + 1):
            ok = True
            for j in range(1, c):
                for i in range(p):
                    if w[m - 1 - i] != w[m - 1 - i - j * p]:
                        ok = False; break
                if not ok: break
            if ok and lastp[m - c * p] != p:
                cnt[m - c * p] += 1; lastp[m - c * p] = p
    return cnt.max(), cnt.argmax()

if __name__ == "__main__":
 lam = np.array([0, 0, 0, 0, 1], np.int64); M = 4
 for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    best, arg = omega(n, lam, M, 20000, 2)
    s = np.array([(arg >> (n - 1 - i)) & 1 for i in range(n)], np.int64)
    w, end = orbit(s, lam, M, 20000)
    d, at = depth(w, n, end, M)
    print(f"n={n} tail={end - n} rootdepth={d} at anchor {at}", flush=True)
