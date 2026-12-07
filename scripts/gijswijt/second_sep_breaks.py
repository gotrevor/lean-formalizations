#!/usr/bin/env -S uv run --quiet --with python-sat --with numba --with numpy python3
"""For starts of length 3q-1: at each best partial match of 2Y'3Y'3 that enters the second Y' copy,
record (Y', index of first mismatch k in the second copy, expected letter, written letter)."""
import sys; sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from collections import Counter
from numba import njit, prange
from c22_entry import curl
from second_sep_partial import root_ok

@njit(parallel=True, cache=True)
def run(q, cap, isroot):
    n = 3*q-1; N = 1 << n
    out = np.full((N, 4), -1, np.int64)   # ycode, k, expected, written  (for deepest match)
    for code in prange(N):
        V = np.zeros(n+cap+1, np.int64)
        for i in range(n): V[i] = 2 + ((code >> (n-1-i)) & 1)
        end = n
        while end < n+cap:
            c = curl(V, end)
            if c == 1 or c >= 4: break
            V[end] = c; end += 1
        bestk = -1
        for g in range(2*q, end - q - 1):
            if V[g] != 2 or V[g+q] != 3: continue
            cy = 0
            for k in range(q-1): cy = cy*2 + (V[g+1+k]-2)
            if not isroot[cy]: continue
            k = 0
            while k < q-1 and g+q+1+k < end and V[g+q+1+k] == V[g+1+k]: k += 1
            if k < q-1 and g+q+1+k < end and k > bestk:
                bestk = k; out[code,0]=cy; out[code,1]=k; out[code,2]=V[g+1+k]; out[code,3]=V[g+q+1+k]
    return out

q = int(sys.argv[1])
isroot = np.zeros(1 << (q-1), np.bool_)
for c in range(1 << (q-1)):
    isroot[c] = root_ok(np.array([2+((c>>(q-2-k))&1) for k in range(q-1)], np.int64), q)
o = run(q, 2000, isroot)
o = o[o[:,0] >= 0]
cnt = Counter((int(a), int(b), int(c), int(d)) for a,b,c,d in o)
print(f"q={q}: starts entering the second copy: {len(o)}")
for (cy,k,e,w),v in cnt.most_common(12):
    Y = "".join(str(2+((cy>>(q-2-j))&1)) for j in range(q-1))
    print(f"  Y'={Y} break at k={k} (of {q-1}) expected {e} wrote {w}: {v}")
print("break letter (expected->written) totals:", Counter((int(c),int(d)) for _,_,c,d in o))
