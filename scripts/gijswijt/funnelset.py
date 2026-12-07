#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Is the funnel set finite?  For each n, the distinct final L-letter windows (death words) over all
{2,3} starts of length n with tail >= T, and how many are new compared with n-1."""
import sys
import numpy as np
from numba import njit, prange
from fuel import run

@njit(parallel=True, cache=True)
def finals(n, T, L):
    N = 1 << n
    out = np.zeros((N, L), np.int64); keep = np.zeros(N, np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, w, _ = run(s, 400)
        if end - n >= T and end >= L:
            keep[code] = 1
            for i in range(L): out[code, i] = w[end - L + i]
    return out, keep

if __name__ == "__main__":
  T, L = int(sys.argv[3]), int(sys.argv[4])
  seen = set()
  for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
      out, keep = finals(n, T, L)
      rows = out[keep == 1]
      ws = set(map(lambda r: "".join(map(str, r)), np.unique(rows, axis=0))) if len(rows) else set()
      new = ws - seen; seen |= ws
      print(f"n={n}: {int(keep.sum())} orbits, {len(ws)} death windows, {len(new)} new, cumulative {len(seen)}", flush=True)
