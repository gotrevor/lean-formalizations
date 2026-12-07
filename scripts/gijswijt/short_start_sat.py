#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Shortest {2,3} start whose orbit ends in a cube of period p past twice its length (SAT).

Is the far cube period linear in the start length?  The best ladder seeds give p / n ~ 3.17
(621/197, 18441/5816), but they are prefixes of cubes.  Here the start is any word.

Encoding: letters x_i (x_i = [V[i] = 3]) for i < L.  Positions i < n are free (the start).  For
n <= i < L the letter is the curl of V[:i], alive: some square ends at i, x_i iff some cube ends at
i, and no 4th power ends at i.  At L, V[:L] ends in a cube of period p.  L ranges over
[max(3p, 2n), max(3p, 2n) + D].  For each n (increasing) report the first satisfiable L.

Usage: short_start_sat.py p nmin nmax D
"""
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool


def alive_orbit(n, L):
    """Clauses for an alive {2,3} orbit on positions < L whose first n letters are free.
    Returns (clauses, x, power) with x(i) = [V[i] = 3] and power(j, y, k) = [V[:j] ends in a k-th
    power of period y]."""
    pool = IDPool()
    x = lambda i: pool.id(("x", i))
    cl = []
    eqs = {}

    def eq(a, b):
        a, b = min(a, b), max(a, b)
        if (a, b) not in eqs:
            e = pool.id(("e", a, b))
            eqs[(a, b)] = e
            cl.extend([[-e, -x(a), x(b)], [-e, x(a), -x(b)], [e, x(a), x(b)], [e, -x(a), -x(b)]])
        return eqs[(a, b)]

    def power(j, y, k):
        es = [eq(t, t + y) for t in range(j - k * y, j - y)]
        v = pool.id(("pw", j, y, k))
        for e in es:
            cl.append([-v, e])
        cl.append([v] + [-e for e in es])
        return v

    for i in range(n, L):
        cl.append([power(i, y, 2) for y in range(1, i // 2 + 1)])
        cubes = [power(i, y, 3) for y in range(1, i // 3 + 1)]
        cl.append([-x(i)] + cubes)
        for c in cubes:
            cl.append([x(i), -c])
        for y in range(1, i // 4 + 1):
            cl.append([-power(i, y, 4)])
    return cl, x, power


def build(n, L, p):
    cl, x, power = alive_orbit(n, L)
    cl.append([power(L, p, 3)])
    return cl, x


def word(model, x, L):
    s = set(v for v in model if v > 0)
    return "".join("3" if x(i) in s else "2" for i in range(L))


if __name__ == "__main__":
    p, nmin, nmax, D = map(int, sys.argv[1:5])
    for n in range(nmin, nmax + 1):
        lo = max(3 * p, 2 * n)
        hit = None
        for L in range(lo, lo + D + 1):
            cl, x = build(n, L, p)
            with Cadical153(bootstrap_with=cl) as s:
                if s.solve():
                    hit = (L, word(s.get_model(), x, L))
                    break
        if hit:
            L, w = hit
            print(f"p={p} n={n}: SAT at L={L} (p/n = {p / n:.2f}); start {w[:n]} orbit {w}", flush=True)
            break
        print(f"p={p} n={n}: UNSAT for L in [{lo}, {lo + D}]", flush=True)
