#!/usr/bin/env -S uv run --quiet python3
"""Count words of length n over k letters in which every prefix of length in [L, n] ends in a
square and in no (M+1)-power.  Level-by-level BFS; prints count per length."""
import sys
from relax import max_suffix_power

def counts(k, M, L, N):
    level = [()]
    out = []
    for n in range(1, N + 1):
        nxt = []
        for w in level:
            for a in range(k):
                v = w + (a,)
                if n - 1 >= L:  # prefix v[:n-1]... constraint on prefix of length n-1 is checked when it was formed
                    pass
                if n <= L or 2 <= max_suffix_power(list(v)) <= M:
                    nxt.append(v)
        # canonicalize first letter to 0 (letter symmetry) for binary
        level = [w for w in nxt if w[0] == 0] if k == 2 else nxt
        out.append(len(level))
    return out, level

if __name__ == "__main__":
    k, M, L, N = map(int, sys.argv[1:5])
    c, lev = counts(k, M, L, N)
    print(c)
