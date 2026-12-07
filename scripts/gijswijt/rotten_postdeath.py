#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Probe: Lean's ext keeps going after death.  Search seam events at ALL steps (uncapped curl),
both letters, for {2,3} starts of length n.  Report starts with events for both letters and
whether any event lies after death."""
import sys
import numpy as np
from numba import njit, prange

@njit(cache=True)
def curl(w, m):
    best = 1
    for p in range(1, m // 2 + 1):
        k = 1
        while (k + 1) * p <= m:
            ok = True
            for i in range(p):
                if w[m - (k + 1) * p + i] != w[m - p + i]:
                    ok = False; break
            if not ok: break
            k += 1
        if k > best: best = k
    return best

@njit(cache=True)
def events(V, n, total, a, death):
    # returns (first event L, its q, any event after death flag, first post-death L)
    first = -1; fq = -1; post = -1
    for L in range(n, total):
        m = L + 1
        cL = V[L]  # curl(V[:L])
        for q in range(1, m // 2 + 1):
            if m % q or V[q - 1] != a: continue
            c = m // q
            if c <= cL: continue
            ok = True
            for i in range(q - 1, L):
                prev = a if i + 1 - q == 0 else V[i - q]
                if V[i] != prev: ok = False; break
            if ok:
                if first < 0: first = L; fq = q
                if L > death and post < 0: post = L
                break
    return first, fq, post

@njit(parallel=True, cache=True)
def sweep(n, T):
    N = 1 << n
    res = np.full((N, 6), -1, np.int64)
    for code in prange(N):
        V = np.zeros(n + T + 1, np.int64)
        for i in range(n): V[i] = 2 + ((code >> (n - 1 - i)) & 1)
        death = -1
        for m in range(n, n + T + 1):
            c = curl(V, m); V[m] = c
            if c == 1 and death < 0: death = m
        f2, q2, p2 = events(V, n, n + T, 2, death)
        f3, q3, p3 = events(V, n, n + T, 3, death)
        res[code, 0] = f2; res[code, 1] = f3; res[code, 2] = p2; res[code, 3] = p3; res[code, 4] = death
    return res

if __name__ == "__main__":
    T = int(sys.argv[3])
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = sweep(n, T)
        both = (r[:, 0] >= 0) & (r[:, 1] >= 0)
        post = (r[:, 2] >= 0) | (r[:, 3] >= 0)
        print(f"n={n}: doubly active (all steps, horizon {T}) {int(both.sum())}; any post-death event {int(post.sum())}", flush=True)
        for code in np.nonzero(both)[0][:5]:
            s = ''.join(str(2 + ((int(code) >> (n - 1 - i)) & 1)) for i in range(n))
            print("   ", s, r[code])
