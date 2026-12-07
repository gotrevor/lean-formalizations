#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Case analysis for a minimal F: window W = X^3 + [3], |X| = y > q, suffix of X^3 of length 2q = 2T.
Check "visible" contradictions: some position p with W[p] < max power visible in W[:p].
Survivors mean the window X^3 3 alone carries no contradiction.  Usage: ./star_window.py QLO QHI [UMAX]"""
import sys, itertools
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from rotten_roots import curl_full

def vis(W, p):
    # max exponent of a suffix power of W[:p] visible inside W[:p]
    best = 1
    for z in range(1, p//2+1):
        k = 1
        while (k+1)*z <= p and all(W[p-(k+1)*z+t] == W[p-z+t] for t in range(z)):
            k += 1
        best = max(best, k)
    return best

def check(W, start):
    for p in range(start, len(W)):
        if W[p] < vis(W, p): return p
    return None

def main():
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2]); umax = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    for q in range(qlo, qhi+1):
        surv = {}; tot = {}
        for code in range(1 << (q-1)):
            Z = [2 + ((code >> (q-2-t)) & 1) for t in range(q-1)]
            A = Z + [3]; w = np.array(A + A + Z, np.int64)
            if curl_full(w, 3*q-1) != 2: continue
            T = Z + [3] + Z; twoT = [2] + T
            for y in range(q+1, 2*q + umax + 1):
                if y < 2*q:
                    X = twoT[2*q - y:]
                    Us = [X]
                else:
                    Us = [list(U) + twoT for U in itertools.product([2,3], repeat=y-2*q)]
                for X in Us:
                    W = X*3 + [3]
                    if W[3*y-2*q:3*y] != twoT: continue
                    # minimality: letter after the 2T copy at i-y is 2
                    if W[3*y-2*q-y+2*q] != 2: continue
                    case = 'A' if y < 2*q else 'B'
                    tot[case] = tot.get(case, 0) + 1
                    bad = check(W, 0)
                    if bad is None:
                        surv.setdefault(case, []).append((''.join(map(str,Z)), y, ''.join(map(str,X))))
        print(f"q={q}: windows {tot}; survivors of visible check: { {k: len(v) for k,v in surv.items()} }")
        for k, v in surv.items():
            for s in v[:3]: print("   ", k, s)


if __name__ == "__main__":
    main()
