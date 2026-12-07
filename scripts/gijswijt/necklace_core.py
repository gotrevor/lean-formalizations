#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""UNSAT cores for the necklace condition: which positions' constraints already exclude every
self-generating necklace of period p?  Each position i in [0, p) gets a selector; the four known
necklaces are blocked only at their own periods.  Reports a minimised core (positions, as offsets
i, so the constraint is on j = 2p + i)."""
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool

def build(p):
    pool = IDPool()
    x = lambda i: pool.id(("x", i % p))
    cl = []
    for a in range(p):
        for b in range(a + 1, p):
            e = pool.id(("e", a, b))
            cl += [[-e, -x(a), x(b)], [-e, x(a), -x(b)], [e, x(a), x(b)], [e, -x(a), -x(b)]]
    def eq(a, b):
        a %= p; b %= p
        if a == b: return None
        return pool.id(("e", min(a, b), max(a, b)))
    def power(j, y, k):
        es = [e for t in range(j - k * y, j - y) if (e := eq(t, t + y)) is not None]
        if not es: return None
        v = pool.id(("pw", j, y, k))
        for e in es: cl.append([-v, e])
        cl.append([v] + [-e for e in es])
        return v
    sel = []
    for i in range(p):
        s = pool.id(("sel", i)); sel.append(s)
        j = 2 * p + i
        cubes = []; always = False
        for y in range(1, j // 3 + 1):
            v = power(j, y, 3)
            if v is None: always = True; break
            cubes.append(v)
        if always: cl.append([-s, x(i)])
        else:
            cl.append([-s, -x(i)] + cubes)
            for v in cubes: cl.append([-s, -v, x(i)])
        for y in range(1, j // 4 + 1):
            v = power(j, y, 4)
            cl.append([-s, -x(i)] if v is None else [-s, -x(i), -v])
    return cl, sel, pool

def core(p):
    cl, sel, _ = build(p)
    with Cadical153(bootstrap_with=cl) as s:
        if s.solve(assumptions=sel): return None
        c = list(s.get_core())
        # greedy minimisation
        i = 0
        while i < len(c):
            trial = c[:i] + c[i + 1:]
            if not s.solve(assumptions=trial): c = trial
            else: i += 1
    return sorted(sel.index(v) for v in c)

def curl(w):
    best, n = 1, len(w)
    for y in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * y <= n and w[n - (k + 1) * y:n - k * y] == w[n - y:]: k += 1
        best = max(best, k)
    return best

def defects(R):
    """Positions i where the third copy of R^3 does not write itself."""
    p = len(R); W = R * 3
    return [i for i in range(p) if curl(W[:2 * p + i]) != W[2 * p + i]]

def near(p, drop):
    """A word satisfying every position's constraint except possibly `drop`."""
    cl, sel, pool = build(p)
    with Cadical153(bootstrap_with=cl) as s:
        if not s.solve(assumptions=[v for i, v in enumerate(sel) if i != drop]): return None
        m = set(l for l in s.get_model() if l > 0)
    return [3 if pool.id(("x", i)) in m else 2 for i in range(p)]

if __name__ == "__main__" and sys.argv[1:2] == ["near"]:
    p, drop = int(sys.argv[2]), int(sys.argv[3])
    R = near(p, drop)
    print("".join(map(str, R)), "defects:", defects(R))
    sys.exit()

if __name__ == "__main__":
    for p in map(int, sys.argv[1:]):
        c = core(p)
        print(f"p={p}: core size {len(c) if c else '-'} positions {c}", flush=True)
