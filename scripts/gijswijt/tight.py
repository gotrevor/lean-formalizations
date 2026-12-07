#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Tight-square statistics.  For every {2,3} start of length n, run the CNC orbit; at each step
record e = max fractional exponent of a suffix repetition, and how many steps remain until death.
Reports, for tight steps (e < phi^2) vs loose steps, the distribution of steps-to-death."""
import sys
import numpy as np
from numba import njit

PHI2 = ((1 + 5 ** 0.5) / 2) ** 2

@njit(cache=True)
def step_info(w, n):
    best = 1; emax = 1.0
    for p in range(1, n // 2 + 1):
        ell = p
        while ell < n and w[n - 1 - ell] == w[n - 1 - ell + p]:
            ell += 1
        e = ell / p
        if e > emax:
            emax = e
        k = ell // p
        if k > best:
            best = k
    return best, emax

@njit(cache=True)
def run_all(n, cap, phi2):
    # hist[tight][d] for d = steps to death (capped at 20)
    hist = np.zeros((2, 21), np.int64)
    w = np.zeros(n + cap + 1, np.int64)
    es = np.zeros(cap + 1)
    for code in range(1 << n):
        for i in range(n):
            w[i] = 2 + ((code >> i) & 1)
        m = n; t = 0
        while t < cap:
            c, e = step_info(w, m)
            es[t] = e
            if c == 1 or c >= 4:
                break
            w[m] = c; m += 1; t += 1
        T = t  # death at step T
        for s in range(T):
            d = T - s
            if d > 20: d = 20
            tight = 1 if es[s] < phi2 else 0
            hist[tight, d] += 1
    return hist

n = int(sys.argv[1])
h = run_all(n, 400, PHI2)
for tight in (0, 1):
    tot = h[tight].sum()
    print("tight" if tight else "loose", tot, " P(death in d steps) d=1..6:",
          [round(h[tight][d] / tot, 3) for d in range(1, 7)], " P(d>=20):", round(h[tight][20] / tot, 3))
