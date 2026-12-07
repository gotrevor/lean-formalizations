#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Open case of never-doubly-active.  Relax the seam event (drop c > curl): count starts where both
2+V[:L] and 3+V[:M] are exact powers (c >= 2) for some L, M >= n, and classify by whether the
smaller-L event's period q and the other's period p satisfy p > (c-1)q (the open case)."""
import sys
import numpy as np
from numba import njit, prange
from rotten import run_clsw

@njit(cache=True)
def events(V, end, n, a, out):
    k = 0
    for L in range(n, end + 1):
        m = L + 1
        for q in range(1, m // 2 + 1):
            if m % q or V[q - 1] != a: continue
            ok = True
            for i in range(q - 1, L):
                prev = a if i + 1 - q == 0 else V[i - q]
                if V[i] != prev: ok = False; break
            if ok and k < out.shape[0]:
                c0 = V[L] if L < end else 1
                out[k, 0] = L; out[k, 1] = q; out[k, 2] = m // q; out[k, 3] = c0; k += 1
    return k

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    res = np.zeros((N, 3), np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, V = run_clsw(s, 600)
        e2 = np.zeros((64, 4), np.int64); e3 = np.zeros((64, 4), np.int64)
        k2 = events(V, end, n, 2, e2); k3 = events(V, end, n, 3, e3)
        if k2 and k3:
            res[code, 0] = 1
            # any pair where both beat curl?  (should be none)
            for i in range(k2):
                for j in range(k3):
                    if e2[i, 2] > e2[i, 3] and e3[j, 2] > e3[j, 3]: res[code, 1] = 1
            # a pair with one beating curl
            for i in range(k2):
                for j in range(k3):
                    if e2[i, 2] > e2[i, 3] or e3[j, 2] > e3[j, 3]: res[code, 2] = 1
    return res

if __name__ == "__main__" and sys.argv[1] != "show":
  for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    r = sweep(n)
    print(f"n={n}: both letters give exact powers {int(r[:,0].sum())}; one of them beats curl {int(r[:,2].sum())}; both beat curl {int(r[:,1].sum())}", flush=True)

def show(n):
    r = sweep(n)
    for code in np.nonzero(r[:, 0])[0]:
        s = np.array([2 + ((int(code) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
        end, V = run_clsw(s, 600)
        e2 = np.zeros((64, 4), np.int64); e3 = np.zeros((64, 4), np.int64)
        k2 = events(V, end, n, 2, e2); k3 = events(V, end, n, 3, e3)
        print(f"  S={''.join(map(str, s))} V={''.join(map(str, V[:end]))}")
        print(f"    2-events (L,q,c,curl): {[tuple(int(v) for v in e2[i]) for i in range(k2)]}")
        print(f"    3-events (L,q,c,curl): {[tuple(int(v) for v in e3[i]) for i in range(k3)]}")

if __name__ == "__main__" and sys.argv[1] == "show":
    for n in map(int, sys.argv[2:]): print("n =", n); show(n)
