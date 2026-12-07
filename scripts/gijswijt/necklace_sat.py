#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Necklace conjecture by SAT.  R in {2,3}^p is self-generating if the third copy of W = R^3
writes itself: for every j in [2p, 3p), curl(W[:j]) = W[j].  Since j >= 2p, curl >= 2 always, so
the condition is: W[j] = 3 iff W[:j] ends in a cube, and W[j] = 3 implies W[:j] ends in no 4th
power.  Every letter of W is R[t mod p], so this is a Boolean formula in x_0..x_{p-1}
(x_i = [R[i] = 3]).  For each p: enumerate all solutions, block whole necklaces (all rotations),
and report the solution necklaces.  Known: 2, 2223, 2223222322233, 222322232232223222323."""
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool

def solve(p, limit=50, k=3):
    """k = 3: CNC (a 3 iff a cube ends here, no 4th power).  k = 4: the lossy-001 sibling
    (a 1 iff a 4th power ends here, no 5th power; letters 0/1 printed as 2/3)."""
    pool = IDPool()
    x = lambda i: pool.id(("x", i % p))
    def eq(a, b):
        a %= p; b %= p
        if a == b: return None            # always true
        a, b = min(a, b), max(a, b)
        return pool.id(("e", a, b))
    cl = []
    for a in range(p):
        for b in range(a + 1, p):
            e = pool.id(("e", a, b))
            cl += [[-e, -x(a), x(b)], [-e, x(a), -x(b)], [e, x(a), x(b)], [e, -x(a), -x(b)]]
    def power(j, y, k):
        """Literal for: W[j-k*y : j] is a k-th power of period y (None = always true)."""
        es = []
        for t in range(j - k * y, j - y):
            e = eq(t, t + y)
            if e is not None: es.append(e)
        if not es: return None
        key = ("pw", j, y, k)
        v = pool.id(key)
        for e in es: cl.append([-v, e])
        cl.append([v] + [-e for e in es])
        return v
    for i in range(p):
        j = 2 * p + i
        cubes = []
        always = False
        for y in range(1, j // k + 1):
            v = power(j, y, k)
            if v is None: always = True; break
            cubes.append(v)
        if always: cl.append([x(i)])
        else:
            cl.append([-x(i)] + cubes)            # 3 -> some cube
            for v in cubes: cl.append([-v, x(i)])  # cube -> 3
        for y in range(1, j // (k + 1) + 1):
            v = power(j, y, k + 1)
            if v is None: cl.append([-x(i)])
            else: cl.append([-x(i), -v])
    found = []
    with Cadical153(bootstrap_with=cl) as s:
        while len(found) < limit and s.solve():
            m = set(l for l in s.get_model() if l > 0)
            R = [3 if x(i) in m else 2 for i in range(p)]
            found.append("".join(map(str, R)))
            for k in range(p):   # block every rotation
                rot = R[k:] + R[:k]
                s.add_clause([-x(i) if rot[i] == 3 else x(i) for i in range(p)])
    return found

def solve_cap(p, K, limit=50):
    """Alphabet {2..K-1}, letter = curl, no K-th power (K = 4 is CNC's {2,3} case).  v(i, m) means
    letter i >= m (m = 3..K-1); letter >= m iff an m-th power ends there; no K-th power."""
    pool = IDPool()
    M = list(range(3, K))
    v = lambda i, m: pool.id(("v", i % p, m))
    cl = []
    for i in range(p):
        for m in M[1:]: cl.append([-v(i, m), v(i, m - 1)])
    def eq(a, b):
        a %= p; b %= p
        if a == b: return None
        a, b = min(a, b), max(a, b)
        return pool.id(("e", a, b))
    for a in range(p):
        for b in range(a + 1, p):
            e = pool.id(("e", a, b))
            for m in M:
                cl += [[-e, -v(a, m), v(b, m)], [-e, v(a, m), -v(b, m)]]
            cl.append([e] + [pool.id(("d", a, b, m)) for m in M])
            for m in M:
                d = pool.id(("d", a, b, m))   # d -> letters differ at threshold m
                cl += [[-d, v(a, m), v(b, m)], [-d, -v(a, m), -v(b, m)]]
    def power(j, y, k):
        es = []
        for t in range(j - k * y, j - y):
            e = eq(t, t + y)
            if e is not None: es.append(e)
        if not es: return None
        w = pool.id(("pw", j, y, k))
        for e in es: cl.append([-w, e])
        cl.append([w] + [-e for e in es])
        return w
    for i in range(p):
        j = 2 * p + i
        for m in M + [K]:
            ps = []; always = False
            for y in range(1, j // m + 1):
                w = power(j, y, m)
                if w is None: always = True; break
                ps.append(w)
            if m == K:
                if always: cl.append([])
                else:
                    for w in ps: cl.append([-w])
            elif always: cl.append([v(i, m)])
            else:
                cl.append([-v(i, m)] + ps)
                for w in ps: cl.append([-w, v(i, m)])
    found = []
    with Cadical153(bootstrap_with=cl) as s:
        while len(found) < limit and s.solve():
            md = set(l for l in s.get_model() if l > 0)
            R = [2 + sum(1 for m in M if v(i, m) in md) for i in range(p)]
            found.append("".join(map(str, R)))
            for k in range(p):
                rot = R[k:] + R[:k]
                s.add_clause([lit for i in range(p) for m in M
                              for lit in ([-v(i, m)] if rot[i] >= m else [v(i, m)])])
    return found

if __name__ == "__main__":
    if sys.argv[3:4] and sys.argv[3].startswith("cap"):
        K = int(sys.argv[3][3:])
        for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
            print(f"K={K} p={p}: {solve_cap(p, K)}", flush=True)
        sys.exit()
    k = 4 if sys.argv[3:] == ["sibling"] else 3
    hits = []   # every progress line repeats the running hit list, so `tail -1` can't hide one
    for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        f = solve(p, k=k)
        if f: hits.append(f"{p}x{len(f)}")
        print(f"p={p}: {len(f)} necklace(s) {f}  | hits so far: {hits or 'none'}", flush=True)
