#!/usr/bin/env -S uv run --quiet python3
"""Relaxation for starts without 3: words over k letters where every prefix of length > L has
curling number in {2} or [4, B].  Exhaustive DFS; prints the longest found (target = survives)."""
import sys
from relax import max_suffix_power

def search(k, B, L, target):
    sys.setrecursionlimit(100000)
    w = []; best = [0, []]
    def go():
        if len(w) > best[0]: best[0] = len(w); best[1] = list(w)
        if len(w) >= target: return True
        for a in range(k):
            if not w and a > 0: break
            w.append(a)
            n = len(w)
            if n <= L: good = True
            else:
                e = max_suffix_power(w)
                good = e == 2 or 4 <= e <= B
            if good and go(): return True
            w.pop()
        return False
    go()
    return best

k, B, L, T = map(int, sys.argv[1:5])
n, w = search(k, B, L, T)
print(f"k={k} B={B} L={L} longest={n}", ''.join(map(str, w))[:100], flush=True)
