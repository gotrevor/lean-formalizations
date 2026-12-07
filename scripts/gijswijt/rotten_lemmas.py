#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Test the last-copy and root-letter lemmas on every alive seam event of {2,3} starts.

Alive event (a, L, q, c): a :: V[:L] = (a Y')^c with c > curl V[:L] >= 2.
* last-copy: if (c-1) q >= n, every letter of Y' = V[:q-1] is >= c - 1.
* root-letter: if (c-1) q - 1 >= n, then c >= a + 1.
Prints, per n: alive events, how many satisfy each hypothesis (teeth), violations, and the
histogram of (a, c) for events whose start contains two periods (2q <= n)."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw
from rotten2 import events

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    res = np.zeros((N, 8), np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, V = run_clsw(s, 600)
        for a in (2, 3):
            e = np.zeros((64, 4), np.int64)
            k = events(V, end, n, a, e)
            for t in range(k):
                L = e[t, 0]; q = e[t, 1]; c = e[t, 2]; cu = e[t, 3]
                if not (c > cu and cu >= 2): continue
                res[code, 0] += 1
                if (c - 1) * q >= n:
                    res[code, 1] += 1
                    for i in range(q - 1):
                        if V[i] < c - 1:
                            res[code, 2] += 1; break
                if (c - 1) * q - 1 >= n:
                    res[code, 3] += 1
                    if c < a + 1: res[code, 4] += 1
                if 2 * q <= n:
                    if a == 3 and c == 3: res[code, 5] += 1
                    else: res[code, 6] += 1
                if c >= 4: res[code, 7] += 1
    return res

if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = sweep(n).sum(axis=0)
        print(f"n={n}: alive events {r[0]}; last-copy hyp {r[1]} viol {r[2]}; root-letter hyp {r[3]} viol {r[4]}; "
              f"2q<=n: (3,c=3) {r[5]} other {r[6]}; c>=4 {r[7]}", flush=True)
