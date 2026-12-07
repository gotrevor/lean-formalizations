#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Does a given start's orbit end in the universal 123-letter tail U?  Prints tail length and the
longest common suffix with U."""
import sys
import numpy as np
from fuel import run

U = "223232223222322322232223232223222322322232223232223222322322232322232223223222322232322232223223222322232322232223223232223"
for spec in sys.argv[1:]:
    s = np.array([int(c) for c in spec], np.int64)
    end, w, _ = run(s, 400)
    x = "".join(map(str, w[:end]))
    L = 0
    while L < min(len(x), len(U)) and x[-1 - L] == U[-1 - L]: L += 1
    print(f"start len {len(s)} tail {end - len(s)} common suffix with U: {L}")
