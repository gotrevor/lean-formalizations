#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Where a start's orbit enters the funnel U: letters of U already in the start, and generated
letters before U begins."""
import sys
import numpy as np
from fuel import run
U = "223232223222322322232223232223222322322232223232223222322322232322232223223222322232322232223223222322232322232223223232223"
for s in sys.argv[1:]:
    end, w, _ = run(np.array([int(c) for c in s], np.int64), 400)
    x = "".join(map(str, w[:end])); st = len(x) - 123
    assert x.endswith(U)
    print(f"n={len(s)} tail={end - len(s)}: generated letters before U {max(0, st - len(s))}, U letters inside the start {max(0, len(s) - st)}")
