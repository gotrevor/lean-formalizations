#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Defects d(u): good Q (M_Q < 3^(u-1), digits {0,1}) with 3^(u-1)+M_Q bad.  N(u+1) = 2N(u) - d(u)."""
import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from letters import tables, bad_witness  # noqa: E402


def tern(x, width):
    s = ""
    for _ in range(width):
        s = str(x % 3) + s
        x //= 3
    return s


A3, tau, sq = tables()
U = int(sys.argv[1])
good = [0]
for u in range(1, U):
    base = 3 ** (u - 1)
    new, bad = [], []
    for q in good:
        w = bad_witness(base + q, A3, tau, sq)
        if w is None:
            new.append(base + q)
        else:
            bad.append((tern(q, u - 1) if u > 1 else "", w))
    good = good + new
    print(u, "N(u+1)=", len(good), "d=", len(bad), bad, flush=True)
