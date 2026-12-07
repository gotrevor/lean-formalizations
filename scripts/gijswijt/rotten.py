#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""CLSW Conjecture 22 (no doubly rotten sequences) via the seam lemma.  For each {2,3} start S of
length n with orbit V, and each prefix letter a, the first seam event is the least L >= n with
a+V[:L] an exact power Y^c (c = (L+1)/|Y|) and c > curl(V[:L]) (V's next letter, or 1 at death).
Check: tau(aS) != tau(S) iff a seam event exists.  Count starts with events for both letters
(doubly active), and doubly rotten ones."""
import sys
import numpy as np
from numba import njit, prange
from sibling import curl_capped

@njit(cache=True)
def run_clsw(start, cap):
    """CLSW convention: append the curling number until it is 1 (a 4 is appended, then 1 follows).
    Returns (end, w): w[:end] is the orbit up to (not including) the 1."""
    n0 = start.shape[0]
    w = np.zeros(n0 + cap + 2, np.int64); w[:n0] = start; n = n0
    while n - n0 < cap:
        c = curl_capped(w, n)
        if c == 1: break
        w[n] = c; n += 1
    return n, w

@njit(cache=True)
def seam_event(V, end, n, a):
    for L in range(n, end + 1):
        c0 = V[L] if L < end else 1
        m = L + 1
        for q in range(1, m // 2 + 1):
            if m % q: continue
            c = m // q
            if c <= c0: continue
            if V[q - 1] != a: continue               # a + V[:q-1] is the root Y
            ok = True
            for i in range(q - 1, L):                # a+V[:L] must be q-periodic: V[i] = (a+V)[i+1-q]
                prev = a if i + 1 - q == 0 else V[i - q]
                if V[i] != prev: ok = False; break
            if ok: return L, q, c
    return -1, -1, -1

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    res = np.zeros((N, 8), np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, V = run_clsw(s, 600); tau = end - n
        res[code, 0] = tau
        for k in range(2):
            a = 2 + k
            s2 = np.zeros(n + 1, np.int64); s2[0] = a; s2[1:] = s
            e2, _ = run_clsw(s2, 600)
            res[code, 1 + k] = e2 - (n + 1)
            L, q, c = seam_event(V, end, n, a)
            res[code, 3 + k] = L; res[code, 5 + k] = q
    return res

if __name__ == "__main__":
 for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
     r = sweep(n)
     tau, t2, t3, L2, L3, q2, q3 = r[:, 0], r[:, 1], r[:, 2], r[:, 3], r[:, 4], r[:, 5], r[:, 6]
     viol = int(((t2 != tau) & (L2 < 0)).sum() + ((t3 != tau) & (L3 < 0)).sum())   # tail changed, no event
     harmless = int(((t2 == tau) & (L2 >= 0)).sum() + ((t3 == tau) & (L3 >= 0)).sum())
     rot = int(((t2 < tau) | (t3 < tau)).sum())
     dact = (L2 >= 0) & (L3 >= 0)
     drot = int(((t2 < tau) & (t3 < tau)).sum())
     print(f"n={n}: seam-lemma violations {viol} (events with unchanged tail: {harmless}); rotten {rot}; doubly active {int(dact.sum())}; doubly rotten {drot}", flush=True)
