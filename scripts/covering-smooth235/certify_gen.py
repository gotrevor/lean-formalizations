#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""certify.py generalized: any prime q in {2,3,5} may be the 'last' (Kraft) prime.
nu = normalized Haar on S_p1 x S_p2 (complements of the pure p1-, p2-power classes).
Bound(delta) = L_mixed + E(G - delta)_+/(1-delta), G = sum_{e>=1} q^-e #{(e1,e2)<=(T1,T2): p1^e1 p2^e2 q^e >= K}.
Exact Fractions.  usage: certify_gen.py  (prints a table)"""
import sys, itertools
from fractions import Fraction as Fr

def geom(p, lo, hi):
    if hi is not None and hi < lo: return Fr(0)
    s = Fr(1, p**lo) * Fr(p, p - 1)
    if hi is not None: s -= Fr(1, p**(hi + 1)) * Fr(p, p - 1)
    return s

def run(K, caps, q, drop=()):
    """caps: dict prime -> cap or None.  returns (best bound, delta)."""
    p1, p2 = [p for p in (2, 3, 5) if p != q]
    def emin(p):
        e = 1
        while p**e < K: e += 1
        return e
    def pw(m, p):
        e = 0
        while m % p == 0: m //= p; e += 1
        return e if m == 1 else None
    eta = {p: 1 / (1 - geom(p, emin(p), caps[p]) + sum(Fr(1, m) for m in drop if pw(m, p))) for p in (p1, p2)}
    def P(p, e):
        if e == 0: return Fr(1)
        v = eta[p] * Fr(1, p**e); assert v <= 1, (p, e, v)
        return v
    S = lambda p: 1 + eta[p] * geom(p, 1, caps[p])
    R = range(0, 9)
    small = [(e1, e2, e) for e1 in R for e2 in R for e in R if (p1**e1 * p2**e2 * q**e < K or p1**e1 * p2**e2 * q**e in drop)
             and all(caps[p] is None or x <= caps[p] for p, x in ((p1, e1), (p2, e2), (q, e)))]
    L = eta[p1] * eta[p2] * (geom(p1, 1, caps[p1]) * geom(p2, 1, caps[p2])
                             - sum(Fr(1, p1**a * p2**b) for a, b, c in small if c == 0 and a >= 1 and b >= 1))
    EG = geom(q, 1, caps[q]) * S(p1) * S(p2) - sum(Fr(1, q**c) * P(p1, a) * P(p2, b) for a, b, c in small if c >= 1)
    def G(t1, t2):
        a = t1 if caps[p1] is None else min(t1, caps[p1]); b = t2 if caps[p2] is None else min(t2, caps[p2])
        return geom(q, 1, caps[q]) * (a + 1) * (b + 1) - sum(Fr(1, q**c) for x, y, c in small if c >= 1 and x <= a and y <= b)
    N = 40
    def law(p):
        hi = caps[p] if caps[p] is not None else N
        return [(t, P(p, t) - (P(p, t + 1) if t < hi else 0)) for t in range(hi + 1)]
    if caps[p1] is None: assert G(N, 0) >= 1
    if caps[p2] is None: assert G(0, N) >= 1
    atoms = {}
    for t1, w1 in law(p1):
        for t2, w2 in law(p2):
            g = G(t1, t2)
            if g < 1: atoms[g] = atoms.get(g, 0) + w1 * w2
    def bound(d):
        return L + (EG - d + sum(w * (d - g) for g, w in atoms.items() if g < d)) / (1 - d)
    best = min((bound(d), d) for d in sorted(set([Fr(0)] + list(atoms))))
    m1 = EG - 1 + sum(w * (1 - g) for g, w in atoms.items())
    if m1 <= 0:
        lim = L + 1 - sum(atoms.values())
        if lim < best[0]: best = (lim, Fr(1))
    return best

if __name__ == "__main__":
    n = None
    cases = [(10, (n, n, n)), (8, (n, n, n)), (8, (8, 3, 2)), (9, (n, n, n)),
             (9, (n, n, 1)), (9, (n, n, 2)), (9, (n, n, 3)), (9, (n, 2, n)), (9, (n, 3, n)), (9, (n, 4, n)), (9, (n, 5, n)),
             (9, (4, n, n)), (9, (5, n, n)), (9, (6, n, n)), (9, (7, n, n)), (9, (8, n, n)),
             (9, (6, 4, 2)), (9, (7, 4, 2)), (9, (8, 4, 2)), (9, (6, 5, 2)), (9, (6, 4, 3)), (9, (7, 5, 3)), (9, (8, 5, 3)), (9, (10, 6, 4))]
    for K, (A, B, C) in cases:
        out = []
        for q in (5, 3, 2):
            v, d = run(K, {2: A, 3: B, 5: C}, q)
            out.append(f"last {q}: {float(v):.5f} (d={d})")
        print(f"K={K} caps {A},{B},{C}:  " + "   ".join(out))
