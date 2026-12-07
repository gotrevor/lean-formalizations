#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Trigger lethality.  For every orbit from {2,3} starts of length n, find every time the generated
part completes a trigger occurrence (trigger with its required preceding letter, fully inside the
orbit, ending past the start).  Lethal = the orbit's remaining letters equal the funnel's remainder
and it dies there.  Report lethal / total per trigger."""
import sys
import numpy as np
from collections import Counter
from numba import njit, prange
from fuel import run

TRIG = {  # funnel: (trigger, required preceding letters)
 "F00": ("23222323", "3"), "F01": ("223222323", "3"), "F02": ("22322232", "3"), "F03": ("23222322", "3"),
 "F04": ("2223222323", "23"), "F05": ("2323222322", "3"), "F06": ("2322322232", "3"), "F07": ("2232223223", "3"),
 "F08": ("22232223223", "23"), "F09": ("222323222322", "23"), "F10": ("22322322232", "3"),
 "F11": ("222322322232", "23"), "F12": ("232223222323", "3"), "F13": ("23222322322232", "3")}

def orbit(s):
    end, w, _ = run(np.array(s, np.int64), 400); return "".join(map(str, w[:end]))

# funnel remainders: orbit of trigger alone
REM = {k: orbit([int(c) for c in t])[len(t):] for k, (t, _) in TRIG.items()}

n = int(sys.argv[1])
tot = Counter(); leth = Counter(); example = {}
for code in range(1 << n):
    x = orbit([2 + ((code >> (n - 1 - i)) & 1) for i in range(n)])
    for k, (t, pre) in TRIG.items():
        start = 0
        while True:
            p = x.find(t, start)
            if p < 0: break
            start = p + 1
            e = p + len(t)
            if e <= n or p == 0 or x[p - 1] not in pre: continue
            tot[k] += 1
            if x[e:] == REM[k]: leth[k] += 1
            else: example.setdefault(k, (x, p))
for k in TRIG:
    print(f"{k} trigger {TRIG[k][0]:>14s}: lethal {leth[k]}/{tot[k]}")
print("non-lethal examples:", {k: (v[0][max(0, v[1]-30):v[1]+30], v[1]) for k, v in list(example.items())[:3]})
