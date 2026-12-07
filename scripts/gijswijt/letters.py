#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Letter model of A^(2): A^(2) = prod_{i>=1} 2 T_{c_i},  c_i = 1 + v_3(i),  T_r = A^(3)[:tau(r)].

A candidate prefix of B^(2)_u with C <= 1 is the first M letters, M having base-3 digits in {0,1}
(van de Pol Lemma 16a).  It has a square suffix iff
  (A) T_{c_M} has a square suffix, or
  (B) some j in {3^e, 2*3^e} has
      (1) c_{M-2j+i} = c_{M-j+i} for 1 <= i < j,
      (2) c_{M-j} >= c_M, W := A3[tau(c_M) : tau(c_{M-j})],
      (3) W is a suffix of T_{c_{M-2j}}  (or W empty when M = 2j).
"""
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import gij  # noqa: E402


def tables(R=80):
    segs, cuts = gij.glue_from_next(2, 343)
    A3 = "".join(segs)
    tau = [None] + cuts[:R + 1]  # tau[r] = cuts[r-1]
    assert tau[1] == 0 and tau[80] == 343, (tau[1], tau[80])
    sq = [False] * (R + 1)
    for r in range(1, R + 1):
        s = A3[:tau[r]]
        sq[r] = any(s[-2 * l:-l] == s[-l:] for l in range(1, len(s) // 2 + 1))
    return A3, tau, sq


def v3(x):
    e = 0
    while x % 3 == 0:
        x //= 3
        e += 1
    return e


def c(i):
    return 1 + v3(i)


def window_ok(M, j, e):
    """Condition (1) via the ruler-sequence criterion (multiples of 3^e in (M-2j, M-j))."""
    p = 3 ** e
    lo, hi = M - 2 * j + 1, M - j - 1
    if lo > hi:
        return True
    x = ((lo + p - 1) // p) * p
    while x <= hi:
        if v3(x) != e or v3(x + j) != e:
            return False
        x += p
    return True


def bad_witness(M, A3, tau, sq):
    if M == 0:
        return None
    cM = c(M)
    if sq[cM]:
        return ("A",)
    e = 0
    while 2 * 3 ** e <= M:
        for j in (3 ** e, 2 * 3 ** e):
            if 2 * j > M or not window_ok(M, j, e):
                continue
            cj = c(M - j)
            if cj < cM:
                continue
            W = A3[tau[cM]:tau[cj]]
            if M == 2 * j:
                if W == "":
                    return ("B", j)
                continue
            Td = A3[:tau[c(M - 2 * j)]]
            if Td.endswith(W):
                return ("B", j)
        e += 1
    return None


def candidates(u):
    """All M < 3^(u-1) with base-3 digits in {0,1}, with their digit strings."""
    out = [0]
    for k in range(u - 1):
        out = out + [x + 3 ** k for x in out]
    return sorted(out)


if __name__ == "__main__":
    A3, tau, sq = tables()
    U = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    for u in range(2, U + 1):
        N = sum(1 for M in candidates(u) if bad_witness(M, A3, tau, sq) is None)
        print(u, N, flush=True)
