#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Is claim (star) local?  Over ALL starts S in {2,3}^n, run the orbit to death and look for a
fully generated factor 2 Z 3 Z 3 (|Z| = q-1, the 2 at index >= n) such that curl(Z3Z3Z) = 2.
If such factors occur in arbitrary orbits, (star) must use that Z3Z3 is the orbit's own prefix.
Reports, per n: count of hits and the largest q, with one example per largest q.
Usage: ./star_local.py NLO NHI [qmin] [gen 0|1] [filt 1|0]"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full


@njit(cache=True)
def zz_curl(V, i, q):
    # curl of Z3Z3Z where Z = V[i+1 : i+q]
    w = np.zeros(3 * q - 1, np.int64)
    for r in range(3):
        for t in range(q - 1): w[r * q + t] = V[i + 1 + t]
        if r < 2: w[r * q + q - 1] = 3
    return curl_full(w, 3 * q - 1)


@njit(parallel=True, cache=True)
def sweep(n, cap, qmin, gen, filt):
    N = 1 << n
    best = np.zeros(N, np.int64); pos = np.zeros(N, np.int64)
    for code in prange(N):
        V = np.zeros(n + cap + 2, np.int64)
        for i in range(n): V[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end = n
        while end < n + cap:
            k = curl_full(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        for i in range(0, end):
            if V[i] != 2: continue
            for q in range(max(qmin, best[code] + 1), (end - i) // 2 + 1):
                if i + 2 * q >= end: break
                if gen == 0 and i < n: break
                if gen == 1 and i + 2 * q < n: continue
                if V[i + q] != 3 or V[i + 2 * q] != 3: continue
                ok = True
                for t in range(q - 1):
                    if V[i + 1 + t] != V[i + q + 1 + t]: ok = False; break
                if not ok: continue
                if filt and zz_curl(V, i, q) != 2: continue
                best[code] = q; pos[code] = i
    return best, pos


def main():
    nlo, nhi = int(sys.argv[1]), int(sys.argv[2])
    qmin = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    gen = int(sys.argv[4]) if len(sys.argv) > 4 else 0   # 0: the 2 generated; 1: only the last 3
    filt = int(sys.argv[5]) if len(sys.argv) > 5 else 1  # 1: require curl(Z3Z3Z) = 2
    for n in range(nlo, nhi + 1):
        best, pos = sweep(n, 600, qmin, gen, filt)
        m = int(best.max())
        hits = int((best > 0).sum())
        msg = f"n={n}: starts with a hit (q>={qmin}): {hits}; largest q = {m}"
        if m > 0:
            code = int(np.argmax(best))
            S = [2 + ((code >> (n - 1 - i)) & 1) for i in range(n)]
            msg += f"; e.g. S={''.join(map(str, S))} 2 at {int(pos[code])}"
        print(msg, flush=True)


if __name__ == "__main__":
    main()
