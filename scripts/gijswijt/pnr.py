#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Point of no return.  For each funnel F and opening length j, count occurrences of F[:j] that end
past the start in orbits of all {2,3} starts of length n, and how many continue exactly as F and
die at its end.  PNR(F) = least j from which every occurrence (with at least one) is lethal."""
import sys, json
import numpy as np
from fuel import run

FUN = json.load(open("funnels.json"))
n = int(sys.argv[1])
orbits = []
for code in range(1 << n):
    s = np.array([2 + ((code >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
    end, w, _ = run(s, 400); orbits.append("".join(map(str, w[:end])))
for k, F in FUN.items():
    rows = []
    for j in range(1, len(F) + 1):
        pre = F[:j]; tot = leth = 0
        for x in orbits:
            st = 0
            while True:
                p = x.find(pre, st)
                if p < 0: break
                st = p + 1
                if p + j <= n: continue
                tot += 1
                if x[p:] == F: leth += 1
        rows.append((j, tot, leth))
    pnr = next((j for j, t, l in rows if all(tt == ll for _, tt, ll in rows[j - 1:])), None)
    nonleth = [(j, t - l) for j, t, l in rows if t != l]
    print(f"{k} len {len(F)}: PNR {pnr}; last non-lethal opening {nonleth[-1] if nonleth else None}", flush=True)
