# HKLT Problem 4: explicit counterexample to Theorem 1.9 without the L = 2^a 3^b 5^c condition.
# X = odd-lift of a covering with distinct moduli 2^a 5^c (all X moduli even, primes {2,5}); covers Z.
# Y = classes 0 mod m, m = multiples of 3 coprime to 10, increasing, until sum 1/m > 1.
# Then the coprimality graph is complete bipartite X|Y, so bound = S_X + S_Y - S_X S_Y = 1 - (S_X-1)(S_Y-1) < 1.
from fractions import Fraction as F
from math import gcd
from itertools import combinations
cov = [[0,2],[3,4],[0,5],[5,8],[1,10],[1,16],[17,20],[25,32],[33,40],[9,80],[133,160]]
L0 = 160
assert all(any(x % m == r for r, m in cov) for x in range(L0))
X = [(0, 2)] + [((2*r+1) % (2*m), 2*m) for r, m in cov]
LX = 320
assert all(any(x % m == r for r, m in X) for x in range(LX)), 'X covers'
assert len({m for _, m in X}) == len(X) and all(m % 2 == 0 and LX % m == 0 for _, m in X)
Y = []; s = F(0); m = 0
while s <= 1:
    m += 1
    if m % 3 == 0 and gcd(m, 10) == 1:
        Y.append(m); s += F(1, m)
SX = sum(F(1, mm) for _, mm in X); SY = s
M = sorted([mm for _, mm in X] + Y)
def bound(M):
    b = sum(F(1, a) for a in M)
    for a, c in combinations(M, 2):
        if gcd(a, c) == 1: b -= F(1, a*c)
    return b
# triples: verify structurally none are pairwise coprime (cheap check: coprime graph bipartite)
Xs = {mm for _, mm in X}
assert all(gcd(a, c) > 1 for a, c in combinations(sorted(Xs), 2))
assert all(gcd(a, c) > 1 for a, c in combinations(Y, 2))
assert all(gcd(a, c) == 1 for a in Xs for c in Y)
B = bound(M)
print('X', X); print('|X|', len(X), 'S_X', SX, float(SX))
print('Y max', Y[-1], '|Y|', len(Y), 'S_Y', float(SY))
print('B', float(B), 'B == 1-(SX-1)(SY-1):', B == 1 - (SX-1)*(SY-1))
print('B < 1:', B < 1, ' 1 - B =', float(1 - B))
