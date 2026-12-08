#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Exact (fractions.Fraction) certificate for the product-measure distortion bound.

Setting: distinct moduli 2^a 3^b 5^c >= K, with optional caps a<=A, b<=B, c<=C (None = unbounded).
nu = normalized Haar measure on S2 x S3, S_p = complement of the pure p-power classes.
  eta_p = 1/(1 - sum_{p^e >= K, e <= cap} p^-e)   (so nu_p(ball of radius p^-e) <= eta_p p^-e)
  L2    = eta2*eta3 * sum_{a,b>=1, 2^a 3^b >= K} 1/(2^a 3^b)      (union bound, mixed 3-smooth classes)
  G(t2,t3) = sum_{c>=1} 5^-c #{(a,b): a<=t2, b<=t3, 2^a 3^b 5^c >= K}   (within caps)
  T_p independent, P(T_p >= e) = eta_p p^-e (e >= 1)
  Bound(delta) = L2 + E (G(T2,T3) - delta)_+ / (1 - delta),  0 <= delta < 1.
Bound(delta) < 1 for some delta  ==>  no covering.
Everything is a finite exact rational computation: E G in closed form, E(delta-G)_+ a finite sum.
usage: certify.py K A B C   (-1 = unbounded)
"""
import sys
from fractions import Fraction as Fr

def geom(p, lo, hi):
    """sum_{e=lo}^{hi} p^-e exactly; hi=None means infinity."""
    if hi is not None and hi < lo: return Fr(0)
    s = Fr(1, p**lo) * Fr(p, p - 1)
    if hi is not None: s -= Fr(1, p**(hi + 1)) * Fr(p, p - 1)
    return s

def run(K, A, B, C, verbose=True):
    cap = {2: A, 3: B, 5: C}
    def emin(p):  # least e>=1 with p^e >= K
        e = 1
        while p**e < K: e += 1
        return e
    pure = {p: geom(p, emin(p), cap[p]) for p in (2, 3)}
    eta = {p: 1 / (1 - pure[p]) for p in (2, 3)}
    def P(p, e):  # P(T_p >= e)
        if e == 0: return Fr(1)
        v = eta[p] * Fr(1, p**e); assert v <= 1
        return v
    def S(p):  # sum_{e=0}^{cap} P(T_p >= e)
        return 1 + eta[p] * geom(p, 1, cap[p])
    small = [(a, b, c) for a in range(0, 8) for b in range(0, 6) for c in range(0, 4)
             if 2**a * 3**b * 5**c < K
             and (A is None or a <= A) and (B is None or b <= B) and (C is None or c <= C)]
    assert K <= 2**7 and K <= 3**5 and K <= 5**3
    # L2: mixed 3-smooth
    L2 = eta[2] * eta[3] * (geom(2, 1, A) * geom(3, 1, B)
                           - sum(Fr(1, 2**a * 3**b) for a, b, c in small if c == 0 and a >= 1 and b >= 1))
    # E G
    EG = geom(5, 1, C) * S(2) * S(3) - sum(Fr(1, 5**c) * P(2, a) * P(3, b) for a, b, c in small if c >= 1)
    # G as a function, exact, by direct count with closed forms in c
    def G(t2, t3):
        a_hi = t2 if A is None else min(t2, A); b_hi = t3 if B is None else min(t3, B)
        n = (a_hi + 1) * (b_hi + 1)
        return geom(5, 1, C) * n - sum(Fr(1, 5**c) for a, b, c in small if c >= 1 and a <= a_hi and b <= b_hi)
    # law of T_p, lumped at the cap (G is constant beyond the cap); for an uncapped prime we
    # enumerate t up to N with G >= 1 beyond (checked), where (delta-G)_+ = 0 for delta <= 1.
    def law(p, capp, N):
        hi = capp if capp is not None else N
        return [(t, P(p, t) - (P(p, t + 1) if t < hi else 0)) for t in range(hi + 1)]
    N = 12
    if A is None: assert G(N, 0) >= 1
    if B is None: assert G(0, N) >= 1
    l2, l3 = law(2, A, N), law(3, B, N)
    assert sum(w for _, w in l2) == 1 and sum(w for _, w in l3) == 1
    atoms = {}
    for t2, w2 in l2:
        for t3, w3 in l3:
            g = G(t2, t3)
            if g < 1: atoms[g] = atoms.get(g, 0) + w2 * w3
    # the lumped top atoms of uncapped primes have G >= 1, so they never enter `atoms`: sound.
    def bound(d):
        Epos = EG - d + sum(w * (d - g) for g, w in atoms.items() if g < d)
        return L2 + Epos / (1 - d)
    # exact minimum over delta in [0,1): E(G-d)_+ is convex piecewise linear, so on each piece
    # (alpha d + beta)/(1-d) is monotone and the infimum over [0,1) is attained at a breakpoint
    # or approached as d -> 1 (limit = L2 + P(G >= 1) ... handled by the last piece's monotonicity).
    cands = sorted(set([Fr(0)] + list(atoms)))
    best = min((bound(d), d) for d in cands)
    # limit d -> 1^-: E(G-d)_+/(1-d).  Numerator at d=1 is E(G-1)_+ =: m1 >= 0.  If m1 > 0 the ratio
    # blows up; if m1 == 0 the limit is the slope P(G >= 1 - 0), covered by the last breakpoint piece.
    m1 = EG - 1 + sum(w * (1 - g) for g, w in atoms.items())
    lim = None if m1 > 0 else L2 + (1 - sum(w for g, w in atoms.items()))  # = L2 + P(G>=1)
    if lim is not None and lim < best[0]: best = (lim, Fr(1))
    if verbose:
        print(f"K={K} caps a<={A} b<={B} c<={C}")
        print(f"  eta2={eta[2]} eta3={eta[3]}  L2={L2} (~{float(L2):.6f})  EG={EG} (~{float(EG):.6f})")
        for d in cands: print(f"    delta={d}: bound={bound(d)} ~ {float(bound(d)):.6f}")
        print(f"  E(G-1)_+ = {m1}")
        print(f"  MIN bound = {best[0]} ~ {float(best[0]):.6f} at delta={best[1]}  ->  "
              f"{'EXCLUDED (bound < 1)' if best[0] < 1 else 'not excluded'}")
    return best

if __name__ == "__main__":
    if len(sys.argv) > 1:
        K, A, B, C = (int(x) for x in sys.argv[1:5])
        run(K, *(None if v < 0 else v for v in (A, B, C)))
    else:
        print("== controls =="); run(10, None, None, None); run(8, None, None, None); run(8, 8, 3, 2)
        print("== open case, no caps =="); run(9, None, None, None)
        print("== the three exclusions =="); run(9, None, None, 1); run(9, None, 2, None); run(9, 4, None, None)
        print("== neighbours =="); run(9, None, None, 2); run(9, 5, None, None); run(9, None, 3, None); run(9,5,3,2)
