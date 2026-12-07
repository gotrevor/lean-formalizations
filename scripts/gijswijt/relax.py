#!/usr/bin/env -S uv run --quiet python3
"""Relaxation R(M): long words over k letters where every prefix of length >= L ends in a
square and no prefix ends in an (M+1)-power.  DFS, reports the longest found."""
import sys

def max_suffix_power(w):
    n = len(w); best = 1
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n and w[n-(k+1)*p:n-k*p] == w[n-p:]:
            k += 1
        best = max(best, k)
    return best

def search(k, M, L, target):
    sys.setrecursionlimit(100000)
    w = []; best = [0, None]
    def ok():
        n = len(w)
        if n <= L: return True
        e = max_suffix_power(w[:n])  # prefix of length n, constraint applies to it
        return 2 <= e <= M
    def go():
        if len(w) > best[0]: best[0] = len(w); best[1] = list(w)
        if len(w) >= target: return True
        for a in range(k):
            w.append(a)
            if ok() and go(): return True
            w.pop()
        return False
    go()
    return best

if __name__ == "__main__":
    k, M, L, T = map(int, sys.argv[1:5])
    n, w = search(k, M, L, T)
    print(k, M, L, n, ''.join(map(str, w))[:200])
