#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Enumerate big patterns (<= 2 classes per part, weights 1 or 1/2/1/2), triangle-free, every class weight >= 1,
up to isomorphism; prune patterns that the C6-style counting argument rules out (no class of weight > 1 reachable);
then run pattern.solve on each at the given t and sizes.

Usage: enum_patterns.py T SA SB SC [--time SEC] [--list]
"""
import argparse, itertools, json, importlib.util, pathlib
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("pattern", pathlib.Path(__file__).with_name("pattern.py"))
pt = importlib.util.module_from_spec(spec); spec.loader.exec_module(pt)

def patterns():
    seen = set(); out = []
    for counts in itertools.product([1, 2], repeat=3):
        classes = [(X, F(1, c)) for X, c in zip("ABC", counts) for _ in range(c)]
        K = len(classes)
        cross = [(a, b) for a in range(K) for b in range(a + 1, K) if classes[a][0] != classes[b][0]]
        for mask in range(1 << len(cross)):
            adj = {cross[i] for i in range(len(cross)) if mask >> i & 1}
            if any(all((min(p, q), max(p, q)) in adj for p, q in [(a, b), (a, c), (b, c)])
                   for a, b, c in itertools.combinations(range(K), 3)
                   if len({classes[a][0], classes[b][0], classes[c][0]}) == 3):
                continue
            if any(pt.weight(classes, adj, k) < 1 for k in range(K)):
                continue
            key = canon(classes, adj)
            if key in seen: continue
            seen.add(key); out.append((classes, sorted(adj)))
    return out

def canon(classes, adj):
    K = len(classes); best = None
    for perm_parts in itertools.permutations("ABC"):
        ren = dict(zip("ABC", perm_parts))
        for perm in itertools.permutations(range(K)):
            if any(ren[classes[k][0]] != classes[perm[k]][0] and False for k in range(K)): pass
            newc = [None] * K
            ok = True
            for k in range(K):
                newc[perm[k]] = (ren[classes[k][0]], classes[k][1])
            # canonical: classes sorted by part
            if [c[0] for c in newc] != sorted(c[0] for c in newc): continue
            e = tuple(sorted((min(perm[a], perm[b]), max(perm[a], perm[b])) for a, b in adj))
            key = (tuple(newc), e)
            if best is None or key < best: best = key
    return best

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("t", type=int)
    for X in "ABC": ap.add_argument("s" + X, type=int)
    ap.add_argument("--time", type=float, default=30); ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    P = patterns()
    print(len(P), "patterns", flush=True)
    for classes, adj in P:
        desc = dict(classes=[f"{X}{str(w)}" for X, w in classes], adj=adj)
        if a.list: print(json.dumps(desc)); continue
        r = pt.solve((classes, adj), a.t, dict(A=a.sA, B=a.sB, C=a.sC), a.time, workers=10)
        print(json.dumps(dict(desc, status=r["status"], best=r.get("best"), bound=r.get("bound"))), flush=True)
