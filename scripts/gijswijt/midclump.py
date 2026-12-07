#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Middle clump: for {2,3} starts of length n with tail in [lo, hi], the distinct final windows of
length L and the longest common final stretch shared by a majority-family."""
import sys
import numpy as np
from collections import Counter
from numba import njit, prange
from fuel import run

@njit(parallel=True, cache=True)
def tails(n):
    N = 1 << n; tl = np.zeros(N, np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, w, _ = run(s, 400); tl[code] = end - n
    return tl

if __name__ != "__main__":
    pass
else:
  n, lo, hi = map(int, sys.argv[1:4])
  tl = tails(n)
  codes = np.nonzero((tl >= lo) & (tl <= hi))[0]
  words = []
  for c in codes:
      s = np.array([2 + ((int(c) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
      end, w, _ = run(s, 400); words.append("".join(map(str, w[:end])))
  for L in (10, 20, 30, 40, 50, 60):
      C = Counter(x[-L:] for x in words if len(x) >= L)
      top = C.most_common(3)
      print(f"L={L}: {len(words)} orbits, {len(C)} windows; top shares {[round(v/len(words),3) for _,v in top]}")
  C = Counter(x[-40:] for x in words); top = C.most_common(1)[0][0]
  fam = [x for x in words if x.endswith(top)]
  L = 0
  while all(len(x) > L for x in fam) and len({x[-1-L] for x in fam}) == 1: L += 1
  print(f"dominant family: {len(fam)} orbits share a final stretch of {L}: {fam[0][-L:]}")
