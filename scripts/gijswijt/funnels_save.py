#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Save the 14 funnel words (starts of length n, tail >= 36) to funnels.json, plus U."""
import sys, json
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
    x = "".join(map(str, w[:end])); groups[x[-50:]].append(x)
out = {}
for k, (win, xs) in enumerate(sorted(groups.items(), key=lambda kv: -len(kv[1]))):
    L = 0
    while all(len(x) > L for x in xs) and len({x[-1 - L] for x in xs}) == 1: L += 1
    out[f"F{k:02d}"] = xs[0][-L:]
out["U"] = "3223232223222322322232223232223222322322232223232223222322322232322232223223222322232322232223223222322232322232223223232223"
json.dump(out, open("funnels.json", "w"), indent=1)
print({k: len(v) for k, v in out.items()})
