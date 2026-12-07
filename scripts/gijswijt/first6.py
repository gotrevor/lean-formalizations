#!/usr/bin/env -S uv run --quiet --with numba --with numpy --with mpmath python3
"""The first 6 in Gijswijt's sequence.

t(4,6) = 6;  t(3,6) = N_3(6) + 1 = 1022;  t(2,6) = N_2(1022) + 1 (exact, levels.py recurrence);
t(1,6) - 1 = N_1(t(2,6)) = 2^(t(2,6)-1) * (c1 - tail),  c1 = 1 - sum_w d(w)/2^w,  0 <= tail <= sum_{w>=U} d(w) 2^-w;
position = beta^(1)(t(1,6)) = eps * 2^(t(1,6)-1),  eps in (eps_1 - 2^-t, eps_1].
"""
import sys

import mpmath

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from levels import N_level, boundaries, ends_in_power  # noqa: E402

N3, _, _, _ = N_level(3, 6)
t36 = N3[6] + 1
assert t36 == 1022
N2, pw2, A4, tau3 = N_level(2, t36)
t26 = N2[t36] + 1
print("t(3,6) =", t36)
print("pw_2 true at u =", [u for u in pw2 if pw2[u]])
print("t(2,6) =", t26)
print("digits of t(2,6):", len(str(t26)))

# level-1 density constant c1 from d(w), w < W
W = 360
L = 400
while True:
    A3, tau2 = boundaries(2, L)
    if len(tau2) - 1 >= W + 1:
        break
    L *= 2
sq = {r: ends_in_power(A3[:tau2[r]], 2) for r in range(1, W + 1)}


def d(u):
    out = int(sq[u])
    for v in range(2, u):
        Wd = A3[tau2[v]:tau2[u]]
        if not sq[v] and len(Wd) <= tau2[v] and A3[:tau2[v]].endswith(Wd):
            out += 1
    return out


mpmath.mp.dps = 120
ds = [d(w) for w in range(1, W)]
print("max d(w), w<", W, "=", max(ds))
c1 = 1 - mpmath.fsum(mpmath.mpf(x) / mpmath.mpf(2) ** w for w, x in enumerate(ds, start=1))
# tail bound: d(w) <= w (one per v < w plus sq) so tail <= sum_{w>=W} w 2^-w = (W+1) 2^-(W-1)
tail = mpmath.mpf(W + 1) / mpmath.mpf(2) ** (W - 1)
print("c1 in [", mpmath.nstr(c1 - tail, 60), ",", mpmath.nstr(c1, 60), "]")
eps1 = mpmath.mpf("3.486698864383655970235872700702220667335")
# log2 log2 position = log2( t(1,6) - 1 + log2 eps ) ;  t(1,6)-1 = 2^(t26-1) * c,  c in [c1 - tail, c1]
LL = (t26 - 1) + mpmath.log(c1, 2)  # + O(2^-(t26)) corrections, far below printed precision
print("log2 log2 (position of first 6) =", mpmath.nstr(LL, 50))
alpha = mpmath.log(mpmath.log(LL, 3), 4)
print("van de Pol alpha (pos = 2^2^3^4^alpha) =", mpmath.nstr(alpha, 40))
open(__file__.rsplit("/", 1)[0] + "/t26.txt", "w").write(str(t26) + "\n")
