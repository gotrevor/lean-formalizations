#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Climb CNC's ladder: from a level-k necklace word R (the orbit prefix that is an exact cube),
seed the next level with prefixes of R^3 of length m and report orbit length and the largest cube
period ending the orbit word.  Ladder so far: 1, 4, 21, 114, 621 (p_{k+1} = 6 p_k - 3 p_{k-1}?
predicts 3384).  Usage: ladder_next.py LEVELFILE m1 m2 [step]  (LEVELFILE holds R as 2/3 digits)."""
import sys
import numpy as np
from numba import njit, prange

@njit(cache=True)
def curl(w, n):
    best = 1
    y = 1
    while (best + 1) * y <= n:
        k = 1
        while (k + 1) * y <= n:
            ok = True
            for i in range(y):
                if w[n - (k + 1) * y + i] != w[n - y + i]: ok = False; break
            if not ok: break
            k += 1
        if k > best: best = k
        y += 1
    return best

@njit(cache=True)
def run(s, cap):
    n = len(s)
    V = np.zeros(n + cap + 2, np.int64)
    V[:n] = s
    L = n
    while L < n + cap:
        c = curl(V, L)
        if c == 1: break
        V[L] = c; L += 1
        if c >= 4: break
    return L, V

@njit(cache=True)
def top_cube(V, L):
    for y in range(L // 3, 0, -1):
        ok = True
        for t in range(L - 2 * y, L):
            if V[t] != V[t - y]: ok = False; break
        if ok: return y
    return 0

@njit(parallel=True, cache=True)
def batch(R, ms, cap):
    out = np.zeros((len(ms), 3), np.int64)
    p = len(R)
    for j in prange(len(ms)):
        m = ms[j]
        s = np.zeros(m, np.int64)
        for i in range(m): s[i] = R[i % p]
        L, V = run(s, cap)
        best = 0; bestL = 0
        for LL in range(max(m + 1, L - 6), L + 1):
            y = top_cube(V, LL)
            if y > best: best = y; bestL = LL
        out[j, 0] = L; out[j, 1] = best; out[j, 2] = bestL
    return out

@njit(parallel=True, cache=True)
def rotations(R, m, cap):
    p = len(R)
    out = np.zeros((p, 3), np.int64)
    for k in prange(p):
        s = np.zeros(m, np.int64)
        for i in range(m): s[i] = R[(k + i) % p]
        L, V = run(s, cap)
        best = 0; bestL = 0
        for LL in range(max(m + 1, L - 6), L + 1):
            y = top_cube(V, LL)
            if y > best: best = y; bestL = LL
        out[k, 0] = L; out[k, 1] = best; out[k, 2] = bestL
    return out

if __name__ == "__main__" and sys.argv[2:3] == ["rot"]:
    R = np.array([int(c) for c in open(sys.argv[1]).read().strip()], np.int64)
    m = int(sys.argv[3])
    out = rotations(R, m, 60000)
    order = np.argsort(-out[:, 0])
    for k in order[:8]:
        L, y, bL = out[k]
        print(f"p={len(R)} rotation {k} seed m={m}: orbit length {L}, tail {L-m}, top cube period near end {y} (ending {bL})", flush=True)
    sys.exit()

if __name__ == "__main__":
    R = np.array([int(c) for c in open(sys.argv[1]).read().strip()], np.int64)
    step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    ms = np.arange(int(sys.argv[2]), int(sys.argv[3]) + 1, step, dtype=np.int64)
    out = batch(R, ms, 40000)
    for m, (L, y, bL) in zip(ms, out):
        print(f"p={len(R)} seed m={m} ({m/len(R):.3f} p): orbit length {L}, tail {L-m}, top cube period near the end {y} (ending {bL})", flush=True)
