#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Doubly-active search by roots.  An alive seam event (a, L, q, c) pins V[:L] = W = Y'(aY')^(c-1)
with |Y'| = q-1, c in {3,4,5} (5 only when curl(W) = 4, the final 4-step), and curl(W) = c-1.  Any start S = W[:n] whose orbit regenerates W is
covered, for every n >= n0(W), so this covers starts of ANY length with an event of period <= Q.
For each such W: run the orbit past L to death and look for an alive event for the other letter b
at any step M >= n0 (both orders of L, M are covered: M < L is checked inside W itself)."""
import sys
import numpy as np
from numba import njit, prange
from sibling import curl_capped

@njit(cache=True)
def curl_full(w, n):
    best = 1
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n:
            ok = True
            for i in range(p):
                if w[n - (k + 1) * p + i] != w[n - p + i]: ok = False; break
            if not ok: break
            k += 1
        if k > best: best = k
    return best

@njit(cache=True)
def is_event(V, M, b):
    # b + V[:M] an exact power Y^d with d > curl(V[:M]) (alive: V[M] exists and curl >= 2)
    c0 = curl_full(V, M)
    m = M + 1
    for q in range(1, m // 2 + 1):
        if m % q or V[q - 1] != b: continue
        d = m // q
        if d <= c0: continue
        ok = True
        for i in range(q - 1, M):
            prev = b if i + 1 - q == 0 else V[i - q]
            if V[i] != prev: ok = False; break
        if ok: return True
    return False

@njit(parallel=True, cache=True)
def search(q, a, c, cap):
    N = 1 << (q - 1)
    found = np.full(N, -1, np.int64); valid = np.zeros(N, np.int64)
    b = 5 - a
    for code in prange(N):
        L = c * q - 1
        V = np.zeros(L + cap + 2, np.int64)
        for i in range(q - 1): V[i] = 2 + ((code >> (q - 2 - i)) & 1)
        for r in range(c - 1):
            V[q - 1 + r * q] = a
            for i in range(q - 1): V[q + r * q + i] = V[i]
        if curl_full(V, L) != c - 1: continue
        # n0: least n such that W[:n]'s orbit regenerates W (curl(W[:m]) == W[m] for m in [n, L))
        n0 = L
        while n0 > 1 and curl_full(V, n0 - 1) == V[n0 - 1]: n0 -= 1
        if n0 == L and False: continue
        valid[code] = 1
        # extend the orbit past L (alive while curl in {2,3})
        end = L
        while end < L + cap:
            k = curl_full(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        last = end + 1 if (end < L + cap and curl_full(V, end) >= 4) else end   # a curl-4 step is still alive
        for M in range(n0, last):
            if is_event(V, M, b): found[code] = M; break
    return found, valid

if __name__ == "__main__":
    Q = int(sys.argv[1])
    tot = 0
    for q in range(2, Q + 1):
        for a in (2, 3):
            for c in (3, 4, 5):
                f, v = search(q, a, c, 300)
                tot += int(v.sum())
                hits = np.nonzero(f >= 0)[0]
                if len(hits):
                    print(f"q={q} a={a} c={c}: DOUBLY ACTIVE roots {len(hits)} e.g. Y'={format(int(hits[0]), f'0{q-1}b').replace('0','2').replace('1','3')} M={int(f[hits[0]])}", flush=True)
        print(f"q<={q}: alive-event roots checked {tot}", flush=True)
