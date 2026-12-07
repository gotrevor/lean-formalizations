#!/usr/bin/env -S uv run --quiet --with numba --with numpy --with mpmath python3
"""Rigorous eps_1 = lim beta^(1)(t)/2^(t-1) and the digit count of the first 5 in Gijswijt's sequence.

sigma^(1)(t) = tau^(1)(t+1) - tau^(1)(t); the T^(1) boundaries are the good letter counts M
(base-3 digits in {0,1}, no square suffix), and a prefix of M letters of A^(2) has length
L(M) = sum_{i<=M} (1 + tau^(2)(1 + v_3(i))).
Tail: eps_1 - eps_U = sum_{t>=U} sigma(t)/2^t, sigma(t) <= beta^(2)(ceil(log2(t+1))+2) < 100*3^(ceil(log2(t+1))+1)
(van de Pol, Ineq. (6) and (7)).
"""
import math
import sys
from fractions import Fraction

import mpmath

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from letters import tables, bad_witness, v3  # noqa: E402
from t15 import N  # noqa: E402
import gij  # noqa: E402

A3, tau, sq = tables()
U = 300


def digits01(M):
    while M:
        if M % 3 == 2:
            return False
        M //= 3
    return True


good = [M for M in range(3 ** 9) if digits01(M) and bad_witness(M, A3, tau, sq) is None]
assert len(good) > U + 1
L = [0]
for i in range(1, good[U + 1] + 1):
    L.append(L[-1] + 1 + tau[1 + v3(i)])
tau1 = [None] + [L[M] for M in good[:U + 2]]  # tau1[t] = |T^(1)_t|
sigma = {t: tau1[t + 1] - tau1[t] for t in range(1, U + 1)}
beta = {1: 1}
for t in range(1, U):
    beta[t + 1] = 2 * beta[t] + sigma[t]

# cross-check against direct block generation
_, b1, _ = gij.blocks(1, 16)
assert all(b1[t] == beta[t] for t in range(1, 17)), [(b1[t], beta[t]) for t in range(1, 17)]

epsU = Fraction(beta[U], 2 ** (U - 1))
tail = sum(Fraction(100 * 3 ** (math.ceil(math.log2(t + 1)) + 1), 2 ** t) for t in range(U, 4 * U))
tail += Fraction(1, 2 ** (2 * U))  # crude bound on t >= 4U, far below the term at t=4U
mpmath.mp.dps = 80
lo, hi = mpmath.mpf(epsU.numerator) / epsU.denominator, mpmath.mpf((epsU + tail).numerator) / (epsU + tail).denominator
print("eps_1 in [", mpmath.nstr(lo, 40), ",", mpmath.nstr(hi, 40), "]")
Nn = N[80]
for e in (lo, hi):
    x = Nn * mpmath.log10(2) + mpmath.log10(e)
    print("log10(position) =", mpmath.nstr(x, 40), " digits =", int(mpmath.floor(x)) + 1)
print("log10 log10(position) =", mpmath.nstr(mpmath.log10(Nn * mpmath.log10(2) + mpmath.log10(lo)), 20))
