#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Triggers: for each of the 14 funnels (from starts of length n, tail >= 36), the shortest prefix
F[:j] of the funnel word F whose orbit regenerates all of F, and the forced letter before it (if
prefixing 2 vs 3 decides entry)."""
import sys
import numpy as np
from collections import defaultdict
from fuel import run
from midclump import tails

def orbit(s):
    end, w, _ = run(np.array(s, np.int64), 400); return [int(v) for v in w[:end]]

n = int(sys.argv[1])
tl = tails(n)
groups = defaultdict(list)
for c in np.nonzero(tl >= 36)[0]:
    s = [2 + ((int(c) >> (n - 1 - i)) & 1) for i in range(n)]
    x = orbit(s); groups[tuple(x[-50:])].append(x)
for k, (win, xs) in enumerate(sorted(groups.items(), key=lambda kv: -len(kv[1]))):
    L = 0
    while all(len(x) > L for x in xs) and len({x[-1 - L] for x in xs}) == 1: L += 1
    F = xs[0][-L:]
    j = next((j for j in range(1, L + 1) if orbit(F[:j]) == F), None)
    pre = {a: orbit([a] + F[:j])[1:] == F for a in (2, 3)} if j else {}
    print(f"F{k:02d} len {L}: trigger j={j} {''.join(map(str, F[:j])) if j else '-'}  entry with 2/3 before: {pre}")
