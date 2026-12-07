#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Second-period copy length inside rooted orbits, for ANY Z (not just the root).
For every generated 2 at i >= 3q0-1 in the orbit of a root of period q0, and every q with V[i+q] = 3
and curl(Z3Z3Z) = 2 (Z = V[i+1:i+q]), j = how many letters of Z3 the orbit copies after 2Z3.
j = q would be the forbidden factor 2Z3Z3.  Prints max j per q, separately for copies cut by death.
Usage: ./star_rooted_copy.py Q0LO Q0HI"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from star_probe import orbits
from star_local import zz_curl

@njit(parallel=True, cache=True)
def scan(out, ends, q0, Q):
    N = out.shape[0]
    MJ = np.full((N, Q), -1, np.int64)   # non-truncated max j per q'
    MT = np.full((N, Q), -1, np.int64)   # truncated-by-death max j per q'
    for code in prange(N):
        end = ends[code]
        if end < 0: continue
        V = out[code]
        for i in range(3*q0-1, end):
            if V[i] != 2: continue
            for q in range(4, min(Q, end - i)):
                if V[i+q] != 3: continue
                j = 0
                while j < q and i+q+1+j < end:
                    want = 3 if j == q-1 else V[i+1+j]
                    if V[i+q+1+j] != want: break
                    j += 1
                trunc = (i+q+1+j >= end) and j < q
                if trunc:
                    if j > MT[code, q] and zz_curl(V, i, q) == 2: MT[code, q] = j
                else:
                    if j > MJ[code, q] and zz_curl(V, i, q) == 2: MJ[code, q] = j
    return MJ, MT

def main():
    Q = 64
    agg = np.full(Q, -1); aggT = np.full(Q, -1)
    for q0 in range(int(sys.argv[1]), int(sys.argv[2])+1):
        out, ends = orbits(q0, 600)
        MJ, MT = scan(out, ends, q0, Q)
        agg = np.maximum(agg, MJ.max(axis=0)); aggT = np.maximum(aggT, MT.max(axis=0))
    print("non-truncated max j by q':", ' '.join(f"{q}:{int(agg[q])}" for q in range(4,Q) if agg[q]>=0))
    print("death-truncated max j by q':", ' '.join(f"{q}:{int(aggT[q])}" for q in range(4,Q) if aggT[q]>=0))


if __name__ == "__main__":
    main()
