#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Support of far cubes in alive {2,3} orbits.

For a maximal p-periodic run [s, s+l) (l >= 3p, primitive root Y = V[s:s+p]) whose third copy lies
past the start, each letter V[s+j], 2p <= j < 3p, is curl(V[:s+j]).  Call it *deficient* when it is
3 but the run alone gives curl 2 (curl(V[s:s+j]) = 2).  Claim (Fine-Wilf + run maximality): a
deficient 3 is witnessed by a cube of period y > j - p (> p).  No deficient 3 means Y is a
self-generating necklace.  This script counts runs by (period, necklace?) and reports any deficient
3 whose largest witnessing cube has period <= j - p (a counterexample to the claim).

Usage: cube_support.py random N TRIALS SEED [MINTAIL]   random {2,3} starts of length N
       cube_support.py file PATH                         one start (2/3 digits)
"""
import sys
import numpy as np
from numba import njit
from ladder_next import run, curl


@njit(cache=True)
def max_cube_ending(V, t):
    best = 0
    for y in range(1, t // 3 + 1):
        ok = True
        for i in range(2 * y):
            if V[t - 3 * y + i] != V[t - y + (i % y)]:
                ok = False
                break
        if ok:
            best = y
    return best


@njit(cache=True)
def analyze(V, L, n, out):
    """out rows: (p, s, l, necklace, ndef, bad) ; returns count."""
    cnt = 0
    for p in range(1, L // 3 + 1):
        i = 0
        while i + p < L:
            if V[i] == V[i + p]:
                j = i
                while j + p < L and V[j] == V[j + p]:
                    j += 1
                l = j - i + p
                s = i
                i = j + 1
                if l < 3 * p or s + 2 * p < n:
                    continue
                prim = True
                for d in range(1, p):
                    if p % d == 0:
                        same = True
                        for k in range(p):
                            if V[s + k] != V[s + (k % d)]:
                                same = False
                                break
                        if same:
                            prim = False
                            break
                if not prim:
                    continue
                ndef = 0
                bad = 0
                for jj in range(2 * p, min(l, 3 * p)):
                    t = s + jj
                    if V[t] == 3 and curl(V[s:t], jj) < 3:
                        ndef += 1
                        y = max_cube_ending(V, t)
                        if y <= jj - p:
                            bad += 1
                if cnt < out.shape[0]:
                    out[cnt, 0] = p; out[cnt, 1] = s; out[cnt, 2] = l
                    out[cnt, 3] = 1 if ndef == 0 else 0
                    out[cnt, 4] = ndef; out[cnt, 5] = bad
                cnt += 1
            else:
                i += 1
    return cnt


def report(start, stats, cap=20000):
    s = np.array(start, np.int64)
    L, V = run(s, cap)
    if L >= len(start) + cap or V[L - 1] >= 4:
        pass
    out = np.zeros((20000, 6), np.int64)
    c = analyze(V, L, len(start), out)
    for p, st, l, neck, ndef, bad in out[:min(c, len(out))]:
        key = (int(p), bool(neck))
        stats[key] = stats.get(key, 0) + 1
        if bad:
            print("COUNTEREXAMPLE to the witness claim:", "".join(map(str, start)), p, st, l, flush=True)
        if not neck and p >= 4:
            stats.setdefault("examples", []).append(("".join(map(str, start)), int(p), int(st), int(ndef)))
    return L - len(start)


if __name__ == "__main__":
    stats = {}
    if sys.argv[1] == "random":
        N, T, seed = map(int, sys.argv[2:5])
        mintail = int(sys.argv[5]) if len(sys.argv) > 5 else 0
        rng = np.random.default_rng(seed)
        done = 0
        for _ in range(T):
            st = list(rng.integers(2, 4, N))
            s = np.array(st, np.int64)
            L, V = run(s, 20000)
            if L - N < mintail:
                continue
            done += 1
            report(st, stats)
        print(f"N={N}: {done} orbits with tail >= {mintail}")
    else:
        st = [int(c) for c in open(sys.argv[2]).read().strip()]
        print("tail", report(st, stats))
    ex = stats.pop("examples", [])
    for k in sorted(stats, key=lambda k: (k[0], k[1])):
        print(f"  period {k[0]:5d} necklace-root={k[1]}: {stats[k]} runs")
    print("non-necklace runs with p >= 4 (first 10):", ex[:10])
