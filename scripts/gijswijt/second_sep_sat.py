#!/usr/bin/env -S uv run --quiet --with python-sat --with numba --with numpy python3
"""Can an alive {2,3} orbit generate 2 Y'3Y' 3, with Y' a 3-event root (curl(Y'3Y'3Y') = 2)?

In random and necklace orbits this happens only for q = |Y'3| <= 3 (clean rerun: mode
`scan` below).  It would kill Conjecture 22's reduced configuration outright: the 2-event's
second period generates exactly this word at p - 1 (`reduced_second_copy_threes`).  SAT: a free
start of length n, then generated letters; the 2 sits at position g >= n.

With `late`, the start runs through 2Y' (length g + q), so only 3Y'3 is generated: the hypothesis
`reduced_second_copy_threes` actually supplies (|S| <= p + q - 1).

With `caseB` (n, gmax ignored), the other half of the reduced configuration: the 2 at p - 1 = g
is a start letter, so 2q <= g < |S| <= 3q - 1; every start length n in (g, 3q - 1] is tried.

With `tight`, the start is everything before the 2 (length g): only the 2 and what follows
are generated, the weakest form of case A.

`tight` is SAT at q = 4 (Y' = 223 at g = 44, Y' = 322 at g = 58), so the arbitrary-history form is
false.  With `short` (n ignored), the believed form `ShortStartSecondSeparatorFree`: every start
length n in [2q, 3q - 1] and every g in [2q, gmax], the 2 in the start or generated.

`enum Q1 Q2` (no SAT): exhaustive form of `short` for q in [Q1, Q2] - every {2,3} start of length
3q - 1 (shorter starts extend to one), orbit run until death (cap counted), pattern searched at
every g >= 2q.

Usage: second_sep_sat.py q n gmax [late|caseB|tight|short]  |  second_sep_sat.py enum Q1 Q2   (every root Y', every g in [n, gmax])
"""
import sys
import numpy as np
from numba import njit, prange
from pysat.solvers import Cadical153
from short_start_sat import alive_orbit, word
from c22_entry import curl


def roots(q):
    for code in range(1 << (q - 1)):
        Y = [3 if (code >> k) & 1 else 2 for k in range(q - 1)]
        E = np.array(Y + [3] + Y + [3] + Y, np.int64)
        if curl(E, len(E)) == 2:
            yield Y


def solve(n, g, pattern):
    L = g + len(pattern)
    cl, x, _ = alive_orbit(n, L)
    for i, a in enumerate(pattern):
        cl.append([x(g + i)] if a == 3 else [-x(g + i)])
    with Cadical153(bootstrap_with=cl) as s:
        if s.solve():
            return word(s.get_model(), x, L)
    return None


@njit(cache=True)
def is_root(V, g, q):
    # V[g+1 : g+2q] = Y'3Y' with curl(Y'3Y'3Y') <= 2
    E = np.zeros(3 * q - 1, np.int64)
    for t in range(3 * q - 1):
        E[t] = 3 if t % q == q - 1 else V[g + 1 + t % q]
    return curl(E, 3 * q - 1) <= 2


@njit(parallel=True, cache=True)
def enum(q, cap, lo, hi):
    # starts with codes in [lo, hi): per-code flags, compact int8
    n = 3 * q - 1
    hit = np.full(hi - lo, -1, np.int32); capped = np.zeros(hi - lo, np.int8)
    for c in prange(hi - lo):
        code = lo + c
        V = np.zeros(n + cap + 1, np.int64)
        for i in range(n): V[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end = n
        while end < n + cap:
            k = curl(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        if end >= n + cap: capped[c] = 1
        hit[c] = scan(V, end, q, 2 * q)
    return hit, capped


@njit(cache=True)
def scan(V, end, q, g0):
    """First g >= g0 with V[g:g+2q+1] = 2 Y'3Y' 3, Y' a root, inside V[:end]; else -1."""
    for g in range(g0, end - 2 * q):
        if V[g] != 2 or V[g + q] != 3 or V[g + 2 * q] != 3: continue
        ok = True
        for k in range(q - 1):
            if V[g + 1 + k] != V[g + 1 + q + k]: ok = False; break
        if ok and is_root(V, g, q):
            return g
    return -1


if __name__ == "__main__" and sys.argv[1] == "enum":
    for q in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
        n = 3 * q - 1; N = 1 << n; CH = 1 << 24
        nhit = ncap = 0; ex = None
        for lo in range(0, N, CH):
            h, c = enum(q, 2000, lo, min(N, lo + CH))
            hs = np.nonzero(h >= 0)[0]
            nhit += len(hs); ncap += int(c.sum())
            if len(hs) and ex is None: ex = (lo + int(hs[0]), int(h[hs[0]]))
        msg = f"q={q}: starts {N}, with 2Y'3Y'3 at g >= 2q: {nhit}, alive at cap 2000: {ncap}"
        if ex:
            msg += f" e.g. start {''.join(str(2 + ((ex[0] >> (n - 1 - i)) & 1)) for i in range(n))} g={ex[1]}"
        print(msg, flush=True)
    sys.exit(0)

if __name__ == "__main__":
    q, n, gmax = map(int, sys.argv[1:4])
    late = "late" in sys.argv[4:]
    nsat = nroots = 0
    for Y in roots(q):
        pat = [2] + Y + [3] + Y + [3]
        hit = None
        if "short" in sys.argv[4:]:
            for nn in range(2 * q, 3 * q):
                for g in range(2 * q, gmax + 1):
                    w = solve(nn, g, pat)
                    if w:
                        hit = (g, w); break
                if hit: break
        elif "caseB" in sys.argv[4:]:
            for g in range(2 * q, 3 * q - 1):
                for nn in range(g + 1, 3 * q):
                    w = solve(nn, g, pat)
                    if w:
                        hit = (g, w); break
                if hit: break
        else:
            for g in range(n, gmax + 1):
                w = solve(g + q if late else (g if "tight" in sys.argv[4:] else n), g, pat)
                if w:
                    hit = (g, w); break
        tag = "".join(map(str, Y))
        print(f"q={q} Y'={tag}: " + (f"SAT g={hit[0]} orbit {hit[1]}" if hit else f"UNSAT n={n} g<={gmax}"), flush=True)
        nroots += 1
        nsat += hit is not None
    # Read this line, not a hand-written grep of the lines above (a filter that cannot match reads as UNSAT).
    print(f"SUMMARY q={q} n={n} gmax={gmax} roots={nroots} sat={nsat}", flush=True)
