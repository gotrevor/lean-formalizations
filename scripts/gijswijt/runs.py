#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Run a lossy machine orbit (binary letters, code string as in lossy.py) and print the
sequence of zero-run lengths between 1s in the tail, plus a second-level coding."""
import sys
import numpy as np
from lossy import curl_capped

def orbit(start, lam, M, cap):
    w = np.zeros(len(start) + cap + 1, np.int64); w[:len(start)] = start; n = len(start)
    while n - len(start) < cap:
        c = curl_capped(w, n, M + 1)
        if c == 1 or c > M: break
        w[n] = lam[c]; n += 1
    return w[:n]

M = int(sys.argv[1]); lam = {2 + i: int(ch) for i, ch in enumerate(sys.argv[2])}
lamarr = np.zeros(M + 2, np.int64)
for k, v in lam.items(): lamarr[k] = v
start = np.array([int(c) for c in sys.argv[3]], np.int64)
w = orbit(start, lamarr, M, int(sys.argv[4]))
s = ''.join(map(str, w))
print("tail", len(w) - len(start))
runs = [len(r) for r in s[len(start):].split('1')]
print(''.join(str(min(r, 9)) for r in runs[:400]))
