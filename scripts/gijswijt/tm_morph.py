#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Search uniform morphisms h: {0,1,2,3} -> {0,1}^k applied to p (Thue-Morse 2-block coding,
OEIS A245188).  Keep h(p) if every prefix of length > L ends in a square and no suffix of any
prefix has exponent > E_num/E_den (checked on a prefix of length N).  Usage: k N L E_num E_den"""
import sys
import numpy as np
from numba import njit

def tm(n):
    return np.array([bin(i).count('1') & 1 for i in range(n)], np.int64)

@njit(cache=True)
def ok(w, N, L, en, ed):
    for n in range(2, N + 1):
        sq = False
        for p in range(1, n // 2 + 1):
            ell = p
            while ell < n and w[n - 1 - ell] == w[n - 1 - ell + p]:
                ell += 1
            if ell * ed > en * p:
                return False
            if ell >= 2 * p:
                sq = True
        if n > L and not sq:
            return False
    return True

@njit(cache=True)
def search(pw, k, N, L, en, ed):
    hits = []
    total = 1 << (4 * k)
    w = np.zeros(N, np.int64)
    for code in range(total):
        # build h(p) prefix
        pos = 0; i = 0
        while pos < N:
            sym = pw[i]
            bitsx = (code >> (sym * k)) & ((1 << k) - 1)
            for j in range(k):
                if pos < N:
                    w[pos] = (bitsx >> (k - 1 - j)) & 1
                    pos += 1
            i += 1
        if ok(w, N, L, en, ed):
            hits.append(code)
    return hits

k, N, L, en, ed = map(int, sys.argv[1:6])
t = tm(N + 2)
pw = np.array([2 * t[i] + t[i + 1] for i in range(N + 1)], np.int64)
hits = search(pw, k, N, L, en, ed)
print("k", k, "hits", len(hits))
for c in hits[:10]:
    imgs = [format((c >> (s * k)) & ((1 << k) - 1), f"0{k}b") for s in range(4)]
    print(imgs)
