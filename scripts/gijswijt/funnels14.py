#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""The funnel family: group orbits (starts of length n, tail >= 36) by final 50-letter window; for
each group, the common final stretch length (the funnel), its tail range, and size."""
import sys
import numpy as np
from collections import defaultdict
from fuel import run
from midclump import tails

n = int(sys.argv[1])
tl = tails(n)
groups = defaultdict(list)
for c in np.nonzero(tl >= 36)[0]:
    s = np.array([2 + ((int(c) >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
    end, w, _ = run(s, 400)
    x = "".join(map(str, w[:end])); groups[x[-50:]].append((x, end - n))
for k, (win, g) in enumerate(sorted(groups.items(), key=lambda kv: -len(kv[1]))):
    xs = [x for x, _ in g]; ts = [t for _, t in g]
    L = 0
    while all(len(x) > L for x in xs) and len({x[-1 - L] for x in xs}) == 1: L += 1
    print(f"F{k:02d}: {len(g):6d} orbits, tails {min(ts)}-{max(ts)}, funnel length {L}, ends ...{win[-12:]}")
