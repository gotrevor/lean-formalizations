#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Exact t(1,5) via N(u+1) = 2 N(u) - d(u),  t(1,5) = N(80) + 1.

d(u) = sq(u) + #{2 <= v < u : not sq(v), and A3[tau(v):tau(u)] is a suffix of A3[:tau(v)]}
where sq(r) = "A3[:tau(r)] has a square suffix".
"""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from letters import tables  # noqa: E402

A3, tau, sq = tables()


def d(u):
    out = int(sq[u])
    for v in range(2, u):
        W = A3[tau[v]:tau[u]]
        if not sq[v] and len(W) <= tau[v] and A3[:tau[v]].endswith(W):
            out += 1
    return out


N = {1: 1}
for u in range(1, 80):
    N[u + 1] = 2 * N[u] - d(u)
if __name__ == "__main__":
    for u in range(1, 21):
        print(u, d(u), N[u + 1])
    print("d(u) for u<80:", [d(u) for u in range(1, 80)])
    print("N(80) =", N[80])
    print("t(1,5) =", N[80] + 1)
    print("ratio N(80)/2^79 =", N[80] / 2 ** 79)
    print("vdB heuristic exponent 418090195952691922788353; diff =", N[80] - 418090195952691922788353)
