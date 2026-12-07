#!/usr/bin/env -S uv run --quiet python3
"""Search binary morphisms 0->u, 1->v (|u|,|v| <= K, u starts with 0, |u| >= 2) whose fixed
point from 0 has every prefix of length >= L ending in a square, max exponent of every suffix
<= E (Fraction), checked on a prefix of length N.  Prints hits with the minimal working L."""
import sys, itertools
from fractions import Fraction

def words(k):
    for n in range(1, k + 1):
        for t in itertools.product('01', repeat=n):
            yield ''.join(t)

def fixed(u, v, N):
    w = '0'
    for _ in range(60):
        w2 = ''.join(u if c == '0' else v for c in w)
        if len(w2) >= N or w2 == w:
            return w2[:N] if w2.startswith(w) else None
        if not w2.startswith(w):
            return None
        w = w2
    return w[:N]

def check(w, E):
    """return the last prefix length that fails (0 if none)"""
    bad = 0
    n_all = len(w)
    for n in range(1, n_all + 1):
        sq = False; over = False
        for p in range(1, n // 2 + 1):
            ell = p
            while ell < n and w[n-1-ell] == w[n-1-ell+p]:
                ell += 1
            if ell >= 2 * p: sq = True
            if Fraction(ell, p) > E: over = True; break
        if over: return None
        if not sq: bad = n
    return bad

K, N, E = int(sys.argv[1]), int(sys.argv[2]), Fraction(sys.argv[3])
for u in words(K):
    if u[0] != '0' or len(u) < 2: continue
    for v in words(K):
        w = fixed(u, v, N)
        if w is None or len(w) < N or '1' not in w: continue
        b = check(w, E)
        if b is not None and b < N // 4:
            print(u, v, "squares from", b + 1, w[:60], flush=True)
