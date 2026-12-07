#!/usr/bin/env -S uv run --quiet python3
"""Find a {2,3} start and a step whose prefix has every suffix repetition of exponent < 13/5
(so < phi^2), curl 2, and which survives at least 20 further steps."""
import itertools
from fractions import Fraction

def info(w):
    n = len(w); best = 1; emax = Fraction(1)
    for p in range(1, n // 2 + 1):
        ell = p
        while ell < n and w[n-1-ell] == w[n-1-ell+p]:
            ell += 1
        emax = max(emax, Fraction(ell, p)); best = max(best, ell // p)
    return best, emax

for n in range(8, 17):
    for t in itertools.product((2, 3), repeat=n):
        w = list(t); hist = []
        while True:
            c, e = info(w); hist.append((c, e))
            if c == 1 or c >= 4: break
            w.append(c)
        T = len(hist) - 1
        for s, (c, e) in enumerate(hist):
            if c == 2 and e < Fraction(13, 5) and T - s > 20:
                print(''.join(map(str, t)), "step", s, "exp", e, "dies at", T); raise SystemExit
