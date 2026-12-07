#!/usr/bin/env -S uv run --quiet --with python-sat --with numba --with numpy python3
"""Longest prefix of 2 Y'3Y' 3 (Y' any 3-event root) written at g >= 2q by a start of length 3q-1."""
import sys; sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from c22_entry import curl

@njit(cache=True)
def root_ok(Y, q):
    E = np.zeros(3*q-1, np.int64)
    for t in range(3*q-1):
        E[t] = 3 if t % q == q-1 else Y[t % q]
    return curl(E, 3*q-1) <= 2

@njit(parallel=True, cache=True)
def run(q, cap, isroot):
    n = 3*q-1; N = 1 << n
    best = np.zeros(N, np.int64)
    for code in prange(N):
        V = np.zeros(n+cap+1, np.int64)
        for i in range(n): V[i] = 2 + ((code >> (n-1-i)) & 1)
        end = n
        while end < n+cap:
            k = curl(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        b = 0
        for g in range(2*q, end):
            if V[g] != 2: continue
            # Y' = V[g+1 : g+q] must be a root (needs q letters after g)
            if g + q > end: continue
            code_y = 0
            for k in range(q-1): code_y = code_y * 2 + (V[g+1+k] - 2)
            if not isroot[code_y]: continue
            m = q            # matched 2 + Y'
            if g + q < end and V[g+q] == 3:
                m = q + 1
                k = 0
                while k < q-1 and g+q+1+k < end and V[g+q+1+k] == V[g+1+k]: k += 1
                m += k
                if k == q-1 and g+2*q < end and V[g+2*q] == 3: m += 1
            if m > b: b = m
        best[code] = b
    return best

if __name__ == "__main__":
  for q in range(int(sys.argv[1]), int(sys.argv[2])+1):
    isroot = np.zeros(1 << (q-1), np.bool_)
    for c in range(1 << (q-1)):
        Y = np.array([2 + ((c >> (q-2-k)) & 1) for k in range(q-1)], np.int64)
        isroot[c] = root_ok(Y, q)
    b = run(q, 2000, isroot)
    vals, cnt = np.unique(b, return_counts=True)
    print(f"q={q} (full word = {2*q+1}): best prefix length -> #starts", dict(zip(vals.tolist(), cnt.tolist())), flush=True)
