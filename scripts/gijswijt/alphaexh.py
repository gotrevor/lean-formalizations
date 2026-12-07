#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Exhaustive max tail of true CNC over all starts of length n from alphabet A."""
import sys
import numpy as np
from numba import njit
from alphasample import tail

@njit(cache=True)
def exh(alpha, n, cap):
    q = alpha.shape[0]; best = 0; w = np.zeros(n, np.int64)
    total = q ** n
    for code in range(total):
        x = code
        for i in range(n):
            w[i] = alpha[x % q]; x //= q
        t = tail(w, alpha, cap)
        if t > best: best = t
    return best

alpha = np.array([int(c) for c in sys.argv[1]], np.int64)
print(sys.argv[1], [exh(alpha, n, 2000) for n in range(1, int(sys.argv[2]) + 1)], flush=True)
