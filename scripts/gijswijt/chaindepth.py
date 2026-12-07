#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Max anchor root depth (distinct witness periods at one anchor; Case B needs it unbounded) over all power-start orbits Y^k, Y in {2,3}^m."""
import sys
import numpy as np
from numba import njit
from fuel import run
from sibling import curl_capped

@njit(cache=True)
def depth(w, n0, end):
    cnt = np.zeros(end + 1, np.int64); lastp = np.zeros(end + 1, np.int64)
    for m in range(n0, end):
        c = curl_capped(w, m)
        if c < 2 or c >= 4: continue
        for p in range(1, m // c + 1):
            ok = True
            for j in range(1, c):
                for i in range(p):
                    if w[m - 1 - i] != w[m - 1 - i - j * p]:
                        ok = False; break
                if not ok: break
            if ok and lastp[m - c * p] != p:
                cnt[m - c * p] += 1; lastp[m - c * p] = p
    return cnt.max(), cnt.argmax()

@njit(cache=True)
def sweep(m, k):
    best = 0; arg = 0; hist = np.zeros(32, np.int64)
    for code in range(1 << m):
        s = np.zeros(m * k, np.int64)
        for r in range(k):
            for i in range(m):
                s[r * m + i] = 2 + ((code >> (m - 1 - i)) & 1)
        if curl_capped(s, m * k) != k: continue
        end, w, _ = run(s, 400)
        dmax, _ = depth(w, m * k, end)
        hist[min(dmax, 31)] += 1
        if dmax > best: best = dmax; arg = code
    return best, arg, hist

if __name__ == "__main__":
  for m in range(1, int(sys.argv[1]) + 1):
    for k in (2, 3):
        b, a, h = sweep(m, k)
        print(f"m={m} k={k} maxdepth={b} Y={format(a, f'0{m}b').replace('0','2').replace('1','3')}",
              {i: int(h[i]) for i in range(32) if h[i]}, flush=True)
