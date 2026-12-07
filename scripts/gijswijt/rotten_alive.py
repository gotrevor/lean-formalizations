#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Alive seam events (curl(V[:L]) >= 2, so c >= 3) for {2,3} starts; for starts with an alive
event for letter a, list exact powers b+V[:M] (any d >= 2, any M <= death) for b != a, classify."""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw
from rotten2 import events

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    res = np.zeros((N, 4), np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, V = run_clsw(s, 600)
        e2 = np.zeros((64, 4), np.int64); e3 = np.zeros((64, 4), np.int64)
        k2 = events(V, end, n, 2, e2); k3 = events(V, end, n, 3, e3)
        al2 = 0; al3 = 0
        for i in range(k2):
            if e2[i, 2] > e2[i, 3] and e2[i, 3] >= 2: al2 += 1
        for i in range(k3):
            if e3[i, 2] > e3[i, 3] and e3[i, 3] >= 2: al3 += 1
        res[code, 0] = al2; res[code, 1] = al3
        res[code, 2] = k2; res[code, 3] = k3
    return res

if __name__ == "__main__":
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = sweep(n)
        a2 = r[:, 0] > 0; a3 = r[:, 1] > 0
        # alive event for one letter + any exact power for the other
        mix = (a2 & (r[:, 3] > 0)) | (a3 & (r[:, 2] > 0))
        print(f"n={n}: alive-2 {int(a2.sum())} alive-3 {int(a3.sum())} both {int((a2&a3).sum())}; alive-one + power-other {int(mix.sum())}", flush=True)

def show(n, lim=40):
    r = sweep(n)
    for code in np.nonzero((r[:, 0] > 0) | (r[:, 1] > 0))[0][:lim]:
        s = np.array([2 + ((int(code) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
        end, V = run_clsw(s, 600)
        out = []
        for a in (2, 3):
            e = np.zeros((64, 4), np.int64); k = events(V, end, n, a, e)
            out.append([tuple(int(v) for v in e[i]) for i in range(k)])
        print(f"S={''.join(map(str, s))} end={end} V+={''.join(map(str, V[n:end]))}  2:{out[0]} 3:{out[1]}")

def pairs(n):
    r = sweep(n)
    for code in np.nonzero(((r[:, 0] > 0) & (r[:, 3] > 0)) | ((r[:, 1] > 0) & (r[:, 2] > 0)))[0]:
        s = np.array([2 + ((int(code) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
        end, V = run_clsw(s, 600)
        ev = {}
        for a in (2, 3):
            e = np.zeros((64, 4), np.int64); k = events(V, end, n, a, e)
            ev[a] = [tuple(int(v) for v in e[i]) for i in range(k)]
        for a, b in ((2, 3), (3, 2)):
            for (L, q, c, cu) in ev[a]:
                if not (c > cu and cu >= 2): continue
                for (M, p, d, cm) in ev[b]:
                    print(f"n={n} S={''.join(map(str, s))} alive {a}-event (L,q,c,curl)=({L},{q},{c},{cu}); {b}-power (M,p,d,curl)=({M},{p},{d},{cm}); "
                          f"{'L<M' if L < M else 'M<L'} p>(c-1)q:{p > (c-1)*q} p<=L:{p <= L}")
