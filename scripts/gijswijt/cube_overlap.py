#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Two cube statistics per orbit: (a) the largest period of a cube made entirely of generated
letters (U21 says <= 21); (b) the largest ratio L/n over cubes X^3 ending at a generated length L
that overlap the start (L - 3y < n) with period y > 21.  If (a) <= 21 and (b) <= c always, then
far out every cube has period <= 21, which proves CNC for {2,3} starts (`cnc23_of_boundedCubes`).
Modes: `all A B` (every start of length A..B), `necklace FILE` (every prefix length of R^3 for
each necklace R listed in a SAT output file, plus every rotation)."""
import sys, re
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten import run_clsw

@njit(cache=True)
def stats(s, n):
    end, V = run_clsw(s, 3000)
    gen = 0; ratio = 0.0
    for L in range(n + 1, end + 1):
        for y in range(1, L // 3 + 1):
            ok = True
            for t in range(L - 2 * y, L):
                if V[t] != V[t - y]: ok = False; break
            if not ok: continue
            if L - 3 * y >= n:
                if y > gen: gen = y
            elif y > 21:
                r = L / n
                if r > ratio: ratio = r
    return gen, ratio, end

@njit(parallel=True, cache=True)
def sweep(n):
    N = 1 << n
    g = np.zeros(N, np.int64); r = np.zeros(N)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        a, b, _ = stats(s, n)
        g[code] = a; r[code] = b
    return g, r

@njit(parallel=True, cache=True)
def necklace_jobs(R):
    p = len(R)
    J = p * 3 * p
    G = np.zeros(J, np.int64); RA = np.zeros(J)
    for job in prange(J):
        k = job // (3 * p); m = job % (3 * p)
        if m < 2: continue
        W = np.zeros(3 * p, np.int64)
        for i in range(3 * p): W[i] = R[(k + i) % p]
        a, b, _ = stats(W[:m].copy(), m)
        G[job] = a; RA[job] = b
    return G.max(), RA.max(), int(np.argmax(RA))

if __name__ == "__main__":
    if sys.argv[1] == "all":
        for n in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            g, r = sweep(n)
            print(f"n={n}: max fully-generated cube period {int(g.max())}; max L/n of start-overlapping cubes with y>21: {r.max():.2f}", flush=True)
    else:
        txt = open(sys.argv[2]).read()
        Rs = [R for line in txt.splitlines() if "0 necklace" not in line for R in re.findall(r"'([23]+)'", line)]
        for R in Rs:
            p = len(R)
            g, r, arg = necklace_jobs(np.array([int(c) for c in R], np.int64))
            k, m = divmod(int(arg), 3 * p)
            print(f"necklace p={p}: max fully-generated cube period {int(g)}; max overlap L/n (y>21) {r:.2f} at rotation {k}, start length {m}", flush=True)
