#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Reduced case of Conjecture 22: how far does the orbit copy its own start after a 2?
For each root Y' (V[:L] = Y'3Y'3Y', curl 2), run the orbit to death; for every p > 2q with
V[p-1] = 2, let k(p) = longest k with V[p:p+k] = V[0:k] (and p+k <= end).  Report the histogram of
max_p k(p) - (q - 1): a 2-power 2 V[:2p-1] needs k = p - 1 > 2q."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full

@njit(parallel=True, cache=True)
def search(q, cap):
    N = 1 << (q - 1)
    best = np.full(N, -10**6, np.int64)
    for code in prange(N):
        L = 3 * q - 1
        V = np.zeros(L + cap + 2, np.int64)
        for i in range(q - 1): V[i] = 2 + ((code >> (q - 2 - i)) & 1)
        for r in range(2):
            V[q - 1 + r * q] = 3
            for i in range(q - 1): V[q + r * q + i] = V[i]
        if curl_full(V, L) != 2: continue
        end = L
        while end < L + cap:
            k = curl_full(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        mk = -1
        for p in range(2 * q + 1, end):
            if V[p - 1] != 2: continue
            k = 0
            while p + k < end and V[p + k] == V[k]: k += 1
            if k > mk: mk = k
        best[code] = mk - (q - 1)
    return best

if __name__ == "__main__":
    for q in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        b = search(q, 400)
        b = b[b > -10**6]
        vals, cnt = np.unique(b, return_counts=True)
        print(f"q={q}: roots {len(b)}; max over roots of (copy length - (q-1)) = {int(b.max())}; "
              f"top: {dict(zip(vals[-4:].tolist(), cnt[-4:].tolist()))}", flush=True)
