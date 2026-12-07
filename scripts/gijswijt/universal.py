#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Do long CNC orbits funnel into one universal tail?  For all {2,3} starts of length n with tail
>= T, count distinct final windows of length L (the last L letters before death)."""
import sys
import numpy as np
from collections import Counter
from fuel import run
from sibling import tail

n, T = int(sys.argv[1]), int(sys.argv[2])
for L in (20, 40, 60, 80, 100):
    C = Counter()
    for code in range(1 << n):
        s = np.array([2 + ((code >> (n - 1 - i)) & 1) for i in range(n)], np.int64)
        if tail(s, 0, 400) < T: continue
        end, w, _ = run(s, 400)
        C["".join(map(str, w[end - L:end]))] += 1
    print(f"L={L}: orbits {sum(C.values())}, distinct final windows {len(C)}; top share {C.most_common(1)[0][1] / sum(C.values()):.2f}")
