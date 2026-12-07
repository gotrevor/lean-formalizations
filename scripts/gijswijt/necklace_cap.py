#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Headroom test for the necklace conjecture.  Alphabet {2, ..., K-1}, letter = curl, death at
curl >= K (K = 4 is CNC's {2,3} convention).  R is self-generating if curl(R R R[:i]) = R[i] for
every i.  Brute force over (K-2)^p roots; prints the periods with self-generating roots."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full

@njit(parallel=True, cache=True)
def sweep(p, K):
    A = K - 2
    N = A ** p
    ok = np.zeros(N, np.int64)
    for code in prange(N):
        W = np.zeros(3 * p, np.int64)
        for i in range(p):
            W[p - 1 - i] = 2 + (code // A ** i) % A
        for i in range(p, 3 * p): W[i] = W[i - p]
        good = 1
        for j in range(2 * p, 3 * p):
            if curl_full(W, j) != W[j]: good = 0; break
        ok[code] = good
    return ok

if __name__ == "__main__":
    K = int(sys.argv[1])
    for p in range(1, int(sys.argv[2]) + 1):
        ok = sweep(p, K)
        hits = np.nonzero(ok)[0]
        if len(hits):
            A = K - 2
            def f(c):
                s = []
                for _ in range(p): s.append(str(2 + c % A)); c //= A
                return "".join(reversed(s))
            print(f"K={K} p={p}: {len(hits)} roots, e.g. {f(int(hits[0]))}", flush=True)
    print("done", flush=True)
