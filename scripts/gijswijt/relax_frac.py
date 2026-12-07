#!/usr/bin/env -S uv run --quiet python3
"""Fractional relaxation: words over k letters where every prefix of length >= L ends in a
square and no prefix of length > L has a suffix of exponent >= e (length/period).  Exhaustive
DFS to target length; prints the longest word found (target reached = survives)."""
import os, sys
from fractions import Fraction
STRICT = os.environ.get("STRICT") == "1"

def ok(w, L, e):
    n = len(w)
    if n <= L:
        return True
    sq = False
    for p in range(1, n // 2 + 1):
        # longest suffix of w with period p
        ell = p
        while ell < n and w[n - 1 - ell] == w[n - 1 - ell + p]:
            ell += 1
        if ell >= 2 * p:
            sq = True
        if (Fraction(ell, p) > e if STRICT else Fraction(ell, p) >= e):
            return False
    return sq

def search(k, L, e, target):
    sys.setrecursionlimit(100000)
    w = []; best = [0, []]
    def go():
        if len(w) > best[0]:
            best[0] = len(w); best[1] = list(w)
        if len(w) >= target:
            return True
        for a in range(k):
            if not w and a > 0:  # letter symmetry
                break
            w.append(a)
            if ok(w, L, e) and go():
                return True
            w.pop()
        return False
    go()
    return best

if __name__ == "__main__":
    k, L = int(sys.argv[1]), int(sys.argv[2]); e = Fraction(sys.argv[3]); T = int(sys.argv[4])
    n, w = search(k, L, e, T)
    print(f"k={k} L={L} e={float(e):.4f} longest={n}", ''.join(map(str, w))[:120], flush=True)
