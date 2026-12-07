#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Tail language of long-lived CNC orbits: over all {2,3} starts of length n with tail >= T,
collect the tail factors (beyond the start) of length k, and the tail's factorization into
2^a 3 blocks (runs of 2s closed by a 3)."""
import sys
from collections import Counter
import numpy as np
from sibling import tail, curl_capped

def orbit(s):
    w = list(s)
    a = np.array(w + [0] * 400, np.int64); n = len(w)
    while True:
        c = curl_capped(a, n)
        if c == 1 or c >= 4: break
        a[n] = c; n += 1
    return a[len(s):n].tolist()

if __name__ == "__main__":
    n, T, k = map(int, sys.argv[1:4])
    fac = Counter(); blocks = Counter(); count = 0
    for code in range(1 << n):
        s = [2 + ((code >> i) & 1) for i in range(n)]
        if tail(np.array(s, np.int64), 0, 400) < T: continue
        count += 1
        t = orbit(s)
        for i in range(len(t) - k + 1):
            fac[tuple(t[i:i + k])] += 1
        st = ''.join(map(str, t)).split('3')
        for b in st[1:-1]:
            blocks[len(b)] += 1
    print("orbits", count)
    print("distinct tail factors of length", k, ":", len(fac), "of", 2 ** k)
    print("block (2^a 3) lengths a:", sorted(blocks.items()))
    missing = [f for f in __import__('itertools').product((2, 3), repeat=k) if f not in fac]
    print("absent factors:", [''.join(map(str, f)) for f in missing][:40])
