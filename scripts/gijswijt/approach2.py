#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Are record approach paths nested?  Print, for each start, the last 60 orbit letters before U
(right-aligned), so common suffixes of approaches line up."""
import sys
import numpy as np
from fuel import run
U = "223232223222322322232223232223222322322232223232223222322322232322232223223222322232322232223223222322232322232223223232223"
rows = []
for s in sys.argv[1:]:
    end, w, _ = run(np.array([int(c) for c in s], np.int64), 400)
    x = "".join(map(str, w[:end]))[:-123]
    rows.append((len(s), end - len(s), x[-70:], len(x) - len(s)))
for n, t, a, g in rows:
    print(f"n={n:2d} tail={t:3d} gen={g:2d} | {a:>70s} |U")
