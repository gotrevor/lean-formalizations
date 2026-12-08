#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Exact arithmetic for Lemma C (one-parity designs).  If every class with modulus 2^a 3^b, a >= 1, lies in the
odd residues, then every (x2 even, x3 not in T) needs Kraft weight >= 1 from the classes with 5 | modulus.
supply(t) = (1-t)(1/40 + 1/4) + 1/16 + 1/8,  demand(t) = (1-t)/2,  t = density of the pure 3-power classes <= 1/6.
With caps (A,B,C) everything is a finite sum; print supply - demand (must be < 0 for every finite caps, -> 0)."""
from fractions import Fraction as Fr
def g(p, lo, hi): return sum(Fr(1, p**e) for e in range(lo, hi + 1))
t = Fr(1, 6); print("limit: supply - demand =", (1 - t) * (Fr(1, 40) + Fr(1, 4)) + Fr(3, 16) - (1 - t) / 2)
for A, B, C in [(6, 4, 2), (8, 5, 3), (12, 8, 5), (20, 12, 8), (40, 25, 15)]:
    t = g(3, 2, B)
    uni = g(5, 2, C) * Fr(1, 2) * (1 - t)
    V = g(5, 1, C) * g(2, 1, A) * (1 - t)
    H = g(5, 1, C) * g(3, 1, B) * Fr(1, 2)
    X = g(5, 1, C) * g(2, 1, A) * g(3, 1, B)
    d = uni + V + H + X - (1 - t) / 2
    print(f"caps ({A},{B},{C}): supply - demand = {float(d):.3e}", "< 0" if d < 0 else ">= 0 !!")
