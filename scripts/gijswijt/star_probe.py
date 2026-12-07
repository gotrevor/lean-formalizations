#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Probe for claim (star) in the reduced case of CLSW Conj. 22.
Root Y' in {2,3}^(q-1), A = Y'3, V[:3q-1] = A A Y' with curl 2; orbit run to death.
For each P >= 2q with V[P] = 2, c(P) = longest copy V[P+1+k] = V[k].
Reports, for copies with c(P) >= q (they reach past the 3 at q-1):
  - break type (orig letter V[c], orbit letter V[P+1+c]) histogram, with c - (q-1);
  - the cube periods x of V[:P+q] (the generated 3 copying V[q-1]) bucketed vs q.
Usage: ./star_probe.py QLO QHI"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from collections import Counter
from rotten_roots import curl_full


@njit(cache=True)
def cube_periods(V, n):
    # all x with V[n-3x:n] = X^3
    out = []
    for x in range(1, n // 3 + 1):
        ok = True
        for i in range(2 * x):
            if V[n - 3 * x + i] != V[n - 2 * x + i]: ok = False; break
        if ok: out.append(x)
    return out


@njit(parallel=True, cache=True)
def orbits(q, cap):
    N = 1 << (q - 1)
    L = 3 * q - 1
    out = np.zeros((N, L + cap + 2), np.int64)
    ends = np.full(N, -1, np.int64)
    for code in prange(N):
        V = out[code]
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
        ends[code] = end
    return out, ends


def copylen(V, end, P):
    k = 0
    while P + 1 + k < end and V[P + 1 + k] == V[k]: k += 1
    return k


def main():
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2])
    for q in range(qlo, qhi + 1):
        out, ends = orbits(q, 600)
        brk = Counter(); xb = Counter(); n_ev = 0
        for code in np.nonzero(ends >= 0)[0]:
            V = out[code]; end = int(ends[code])
            for P in range(2 * q, end):
                if V[P] != 2: continue
                c = copylen(V, end, P)
                if c < q: continue
                n_ev += 1
                tag = (c - (q - 1), int(V[c]), int(V[P + 1 + c]) if P + 1 + c < end else -1)
                brk[tag] += 1
                xs = cube_periods(V, P + q)
                for x in xs:
                    xb["x<q" if x < q else ("x=q" if x == q else ("q<x<2q" if x < 2 * q else "x>=2q"))] += 1
        print(f"q={q}: events c>=q: {n_ev}; breaks (excess, orig, orbit): {sorted(brk.items())}")
        print(f"      cube periods at P+q: {dict(xb)}", flush=True)


if __name__ == "__main__":
    main()
