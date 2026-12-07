#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Random starts of length n over a given alphabet (true CNC: append curl; die when curl = 1
or curl is not in the start's alphabet, which forces a 1 next).  Reports the max tail found."""
import sys
import numpy as np
from numba import njit

@njit(cache=True)
def curl_capped(w, n, cap):
    best = 1
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n:
            ok = True
            for i in range(p):
                if w[n - (k + 1) * p + i] != w[n - p + i]:
                    ok = False; break
            if not ok: break
            k += 1
            if k >= cap: return cap
        if k > best: best = k
    return best

@njit(cache=True)
def tail(w0, alpha, cap):
    n0 = w0.shape[0]
    w = np.zeros(n0 + cap + 2, np.int64); w[:n0] = w0; n = n0
    while n - n0 < cap:
        c = curl_capped(w, n, 50)
        ok = False
        for a in alpha:
            if a == c: ok = True
        if c == 1 or not ok: return n - n0
        w[n] = c; n += 1
    return cap

@njit(cache=True)
def sample(alpha, n, trials, cap, seed):
    np.random.seed(seed)
    best = 0; bestw = np.zeros(n, np.int64)
    w = np.zeros(n, np.int64)
    for t in range(trials):
        for i in range(n): w[i] = alpha[np.random.randint(alpha.shape[0])]
        x = tail(w, alpha, cap)
        if x > best: best = x; bestw[:] = w
    return best, bestw

if __name__ == "__main__":
    alpha = np.array([int(c) for c in sys.argv[1]], np.int64)
    n, trials = int(sys.argv[2]), int(sys.argv[3])
    b, w = sample(alpha, n, trials, 5000, 1)
    print("alphabet", sys.argv[1], "n", n, "max tail", b, ''.join(map(str, w)))
