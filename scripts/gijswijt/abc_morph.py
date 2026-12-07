#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Morphisms s on {a,b,c} (s(a) starts with a, |images| <= K), fixed point from a, coded
a->0001, b->001, c->01; keep if the binary word is square-ending past L with exponent <= 3."""
import sys, itertools
import numpy as np
from numba import njit

CODE = {0: [0, 0, 0, 1], 1: [0, 0, 1], 2: [0, 1]}

@njit(cache=True)
def ok(w, N, L):
    for n in range(2, N + 1):
        sq = False
        for p in range(1, n // 2 + 1):
            ell = p
            while ell < n and w[n - 1 - ell] == w[n - 1 - ell + p]:
                ell += 1
            if ell > 3 * p:
                return False
            if ell >= 2 * p:
                sq = True
        if n > L and not sq:
            return False
    return True

def fixed(imgs, need):
    w = [0]
    for _ in range(40):
        w2 = [x for c in w for x in imgs[c]]
        if w2[:len(w)] != w: return None
        if len(w2) == len(w): return None
        w = w2
        if len(w) >= need: return w
    return w

def main():
    pass

if __name__ == "__main__":
  K, N, L = map(int, sys.argv[1:4])
  words = [list(t) for n in range(1, K + 1) for t in itertools.product(range(3), repeat=n)]
  aw = [x for x in words if x[0] == 0 and len(x) >= 2]
  hits = 0
  for ia in aw:
      for ib in words:
          for ic in words:
              fp = fixed({0: ia, 1: ib, 2: ic}, N)
              if fp is None: continue
              bw = [b for c in fp for b in CODE[c]]
              if len(bw) < N: continue
              if ok(np.array(bw[:N], np.int64), N, L):
                  hits += 1
                  if hits <= 10: print(ia, ib, ic, ''.join(map(str, bw[:60])), flush=True)
  print("hits", hits)
