#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Fuel probe for a potential function.  Along orbits of power starts Y^k (Y in {2,3}^m, k in {2,3}),
at each step n record R = steps until death and the active periods: p is active when the prefix
w[:n] ends in a square of period p.  Fuel candidates: Pmax = largest active period, and
Pmin = smallest.  Report max R / Pmax: if bounded, life is paid for by the largest live square."""
import sys
import numpy as np
from numba import njit
from sibling import curl_capped

@njit(cache=True)
def run(s, cap):
    n0 = s.shape[0]
    w = np.zeros(n0 + cap + 2, np.int64); w[:n0] = s; n = n0
    pmax = np.zeros(n0 + cap + 2, np.int64)
    while n - n0 < cap:
        c = curl_capped(w, n)
        pm = 0
        for p in range(1, n // 2 + 1):
            sq = True
            for i in range(p):
                if w[n - 1 - i] != w[n - 1 - i - p]:
                    sq = False; break
            if sq: pm = p
        pmax[n] = pm
        if c == 1 or c >= 4:
            return n, w, pmax
        w[n] = c; n += 1
    return n, w, pmax

@njit(cache=True)
def sweep(m, k, cap, out):
    # out[P, R]-style table: for each Pmax value (capped 200), the largest remaining life seen
    for code in range(1 << m):
        s = np.zeros(m * k, np.int64)
        for r in range(k):
            for i in range(m):
                s[r * m + i] = 2 + ((code >> (m - 1 - i)) & 1)
        if curl_capped(s, m * k) != k: continue
        end, w, pmax = run(s, cap)
        for n in range(m * k, end):
            P = min(pmax[n], 199); R = end - n
            if R > out[P]: out[P] = R

if __name__ == "__main__":
  m1, m2 = int(sys.argv[1]), int(sys.argv[2])
  out = np.zeros(200, np.int64)
  for m in range(m1, m2 + 1):
    for k in (2, 3):
        sweep(m, k, 400, out)
  print("Pmax: max remaining life")
  print({P: int(out[P]) for P in range(200) if out[P]})
