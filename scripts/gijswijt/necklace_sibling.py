#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Self-generating necklaces for the lossy-001 sibling (letters: curl 2,3 -> 0, curl 4 -> 1;
alive while curl in [2,4]).  R in {0,1}^p is self-generating if for every j in [2p, 3p),
c = curl(W[:j]) (W = R^3) lies in [2, 4] and code(c) = W[j].  Compare with CNC's four necklaces
(periods 1, 4, 13, 21) and the sibling's ladder 1 -> 5 -> 36 -> 268."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full

@njit(parallel=True, cache=True)
def sweep(p):
    N = 1 << p
    ok = np.zeros(N, np.int64)
    for code in prange(N):
        W = np.zeros(3 * p, np.int64)
        for i in range(p): W[i] = (code >> (p - 1 - i)) & 1
        for i in range(p, 3 * p): W[i] = W[i - p]
        good = 1
        for j in range(2 * p, 3 * p):
            c = curl_full(W, j)
            if c < 2 or c > 4: good = 0; break
            if (1 if c == 4 else 0) != W[j]: good = 0; break
        ok[code] = good
    return ok

if __name__ == "__main__":
    for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        ok = sweep(p)
        hits = np.nonzero(ok)[0]
        f = lambda c: ''.join(str((int(c) >> (p - 1 - i)) & 1) for i in range(p))
        if len(hits): print(f"p={p}: {len(hits)} roots, e.g. {f(hits[0])}", flush=True)
    print("done", flush=True)
