#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""The universal death funnel U (123 letters).  (1) For which j does the orbit of U[:j] regenerate
exactly U and die?  (2) For each j, the fraction of free prefixes X (|X| = f) for which the orbit of
X + U[:j] still ends in U with tail 123 - j (no interference)."""
import sys
import numpy as np
from fuel import run

U = [int(c) for c in "223232223222322322232223232223222322322232223232223222322322232322232223223222322232322232223223222322232322232223223232223"]
ok = []
for j in range(1, 124):
    end, w, _ = run(np.array(U[:j], np.int64), 400)
    if list(w[:end]) == U: ok.append(j)
print("U[:j] regenerates U for j in", ok[:3], "...", ok[-3:], f"({len(ok)} values; min {min(ok)})")
f = int(sys.argv[1])
for j in sorted({min(ok), min(ok) + 1, min(ok) + 2, 20, 30, 40}):
    good = 0
    for code in range(1 << f):
        X = [2 + ((code >> (f - 1 - i)) & 1) for i in range(f)]
        end, w, _ = run(np.array(X + U[:j], np.int64), 400)
        if end - (f + j) == 123 - j and list(w[end - 123:end]) == U: good += 1
    print(f"j={j} (tail {123 - j}): {good}/{1 << f} free prefixes of length {f} keep the funnel")
