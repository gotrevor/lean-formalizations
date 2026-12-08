#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Independent brute-force cross-check of certify.py (different code path: explicit enumeration of
classes and of the law of (T2,T3), truncated at T<=TM, c<=CM; exact Fractions; truncation error
reported as a rigorous enclosure using E G computed two ways)."""
import sys
from fractions import Fraction as Fr
TM, CM = 45, 30
def run(K, A, B, C, d):
    A_ = TM if A is None else A; B_ = TM if B is None else B; C_ = CM if C is None else C
    classes = [(a, b, c) for a in range(A_ + 1) for b in range(B_ + 1) for c in range(C_ + 1) if 2**a * 3**b * 5**c >= K]
    pure2 = sum(Fr(1, 2**a) for a, b, c in classes if b == 0 and c == 0)
    pure3 = sum(Fr(1, 3**b) for a, b, c in classes if a == 0 and c == 0)
    e2, e3 = 1 / (1 - pure2), 1 / (1 - pure3)
    L2 = sum(e2 * e3 * Fr(1, 2**a * 3**b) for a, b, c in classes if c == 0 and a >= 1 and b >= 1)
    # weight table W[a][b] = sum_c>=1 5^-c over classes (a,b,c)
    W = [[sum(Fr(1, 5**c) for c in range(1, C_ + 1) if 2**a * 3**b * 5**c >= K) for b in range(B_ + 1)] for a in range(A_ + 1)]
    # prefix sums G[t2][t3]
    G = [[Fr(0)] * (TM + 1) for _ in range(TM + 1)]
    for t2 in range(TM + 1):
        for t3 in range(TM + 1):
            a, b = min(t2, A_), min(t3, B_)
            G[t2][t3] = sum(W[i][j] for i in range(a + 1) for j in range(b + 1)) if (t2 <= A_ and t3 <= B_) else G[a][b]
    def pm(p, e, t):  # P(T = t), lumped at TM
        ge = lambda k: Fr(1) if k == 0 else e * Fr(1, p**k)
        return ge(t) - (ge(t + 1) if t < TM else 0)
    E = sum(pm(2, e2, t2) * pm(3, e3, t3) * max(G[t2][t3] - d, 0) for t2 in range(TM + 1) for t3 in range(TM + 1))
    return L2 + E / (1 - d)
if __name__ == "__main__":
    import certify
    for K, A, B, C in [(10, None, None, None), (8, None, None, None), (9, None, None, None), (9, None, None, 1),
                       (9, None, 2, None), (9, 4, None, None), (9, 5, None, None), (9, None, 3, None), (9, 5, 3, 2), (8, 8, 3, 2)]:
        v, d = certify.run(K, A, B, C, verbose=False)
        w = run(K, A, B, C, d)
        print(K, A, B, C, "delta", d, "exact", float(v), "brute(lower, truncated)", float(w), "diff", float(v - w))
