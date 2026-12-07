#!/usr/bin/env -S uv run --quiet --with python-sat --with numba --with numpy python3
"""Collision test: a {2,3} word with V[g] = 2, V[g+1 : g+2q+1] = Y'3Y'3 (Y' a root), and two cubes
ending just before t1 < t2 (positions in the second copy, t_i in (g+q, g+2q]), periods r1 != r2,
each covering g.  Pure word combinatorics (no orbit).  Report satisfiable (r1, r2) pairs."""
import sys; sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from second_sep_sat import roots

def sat(q, Y, g, t1, r1, t2, r2):
    L = max(t1, t2) + 1
    pool = IDPool(); x = lambda i: pool.id(i)   # x(i) = [V[i] = 3]
    cl = []
    pat = [2] + Y + [3] + Y + [3]
    for i, a in enumerate(pat):
        if g + i < L: cl.append([x(g+i)] if a == 3 else [-x(g+i)])
    for t, r in ((t1, r1), (t2, r2)):
        if t - 3*r < 0 or t - 3*r > g: return None
        for s in range(t - 2*r, t):
            cl += [[-x(s), x(s-r)], [x(s), -x(s-r)]]
    with Cadical153(bootstrap_with=cl) as S:
        return S.solve()

q = int(sys.argv[1]); RMAX = int(sys.argv[2])
for Y in roots(q):
    g = 3*RMAX
    hits = set()
    for t1 in range(g+q+1, g+2*q+1):
        for t2 in range(t1+1, g+2*q+1):
            for r1 in range(q+1, RMAX+1):
                for r2 in range(q+1, RMAX+1):
                    if r1 == r2: continue
                    if sat(q, Y, g, t1, r1, t2, r2): hits.add((r1, r2))
    close = sorted((a, b) for a, b in hits if min(a, b) <= max(a, b) <= 2*min(a, b))
    print(f"q={q} Y'={''.join(map(str,Y))}: satisfiable period pairs {len(hits)}, of which close (<= 2x) {close[:12]}", flush=True)
