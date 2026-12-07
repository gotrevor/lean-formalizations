#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Trace one orbit of a lossy exponent machine: prints the orbit word, its tail length, and
the period/exponent of the deciding witness at sampled steps.  Usage: M lam start cap"""
import sys
import numpy as np

def curl_info(w):
    n = len(w); best = (1, n)
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n and w[n-(k+1)*p:n-k*p] == w[n-p:]:
            k += 1
        if k > best[0]:
            best = (k, p)
    return best

M = int(sys.argv[1]); lam = {2 + i: int(ch) for i, ch in enumerate(sys.argv[2])}
w = [int(ch) for ch in sys.argv[3]]; cap = int(sys.argv[4]); n0 = len(w)
hist = []
while len(w) - n0 < cap:
    k, p = curl_info(w)
    hist.append((len(w), k, p))
    if k == 1 or k > M:
        break
    w.append(lam[k])
print("tail", len(w) - n0, "death exponent", hist[-1][1])
print(''.join(map(str, w)))
big = [(m, k, p) for m, k, p in hist if p > 30]
print("deciding periods > 30:", big[:60])
