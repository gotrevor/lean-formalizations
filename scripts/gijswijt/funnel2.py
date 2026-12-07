#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Which free prefixes X keep the funnel at entry j = 11?  Split by X's last letter, and count
interference by free length f.  Parallel numba version."""
import sys
import numpy as np
from numba import njit, prange
from fuel import run

U = np.array([int(c) for c in "223232223222322322232223232223222322322232223232223222322322232322232223223222322232322232223223222322232322232223223232223"], np.int64)

@njit(parallel=True, cache=True)
def count(f, j, U):
    N = 1 << f
    good = np.zeros(N, np.int64)
    for code in prange(N):
        s = np.zeros(f + j, np.int64)
        for i in range(f): s[i] = 2 + ((code >> (f - 1 - i)) & 1)
        s[f:] = U[:j]
        end, w, _ = run(s, 400)
        if end - (f + j) == 123 - j:
            ok = 1
            for i in range(123):
                if w[end - 123 + i] != U[i]: ok = 0; break
            good[code] = ok
    return good

j = int(sys.argv[1])
for f in range(1, int(sys.argv[2]) + 1):
    g = count(f, j, U)
    last = np.array([(c & 1) for c in range(1 << f)])   # 0 -> X ends in 2, 1 -> ends in 3
    print(f"f={f}: ends-in-2 good {int(g[last == 0].sum())}/{1 << (f-1)}, ends-in-3 good {int(g[last == 1].sum())}/{1 << (f-1)}", flush=True)
