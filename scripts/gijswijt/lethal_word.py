#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Is the word 32232322232 (U's opening) lethal everywhere?  Count occurrences generated entirely by
the orbit (starting at or after the start's end), in orbits of all {2,3} starts of length n (parallel), and how many are followed by exactly
the rest of U and death."""
import sys, json
import numpy as np
from numba import njit, prange
from fuel import run

FUN = json.load(open("funnels.json"))
U = np.array([int(c) for c in FUN["U"]], np.int64)

@njit(parallel=True, cache=True)
def scan(n, U, j):
    N = 1 << n
    tot = np.zeros(N, np.int64); leth = np.zeros(N, np.int64); bad = np.full(N, -1, np.int64)
    for code in prange(N):
        s = np.zeros(n, np.int64)
        for i in range(n): s[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end, w, _ = run(s, 400)
        for p in range(0, end - j + 1):
            if p < n: continue
            ok = True
            for i in range(j):
                if w[p + i] != U[i]: ok = False; break
            if not ok: continue
            tot[code] += 1
            if end - p == U.shape[0]:
                same = True
                for i in range(U.shape[0]):
                    if w[p + i] != U[i]: same = False; break
                if same: leth[code] += 1; continue
            bad[code] = p
    return tot, leth, bad

j = int(sys.argv[2])
for n in range(int(sys.argv[1].split(":")[0]), int(sys.argv[1].split(":")[1]) + 1):
    tot, leth, bad = scan(n, U, j)
    nb = int((tot != leth).sum())
    print(f"n={n} opening {FUN['U'][:j]}: occurrences {int(tot.sum())}, lethal {int(leth.sum())}, starts with a non-lethal one {nb}", flush=True)
    if nb:
        c = int(np.nonzero(tot != leth)[0][0])
        print("   e.g. start", format(c, f"0{n}b").replace("0", "2").replace("1", "3"), "at", int(bad[c]))
