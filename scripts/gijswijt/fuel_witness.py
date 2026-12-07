#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Find a power start Y^k and step n where the largest active square period is 1 but remaining life
is maximal (counterexample to 'life is paid for by the largest live square')."""
import numpy as np
from fuel import run
from sibling import curl_capped

best = (0,)
for m in range(1, 15):
    for k in (2, 3):
        for code in range(1 << m):
            Y = [2 + ((code >> (m - 1 - i)) & 1) for i in range(m)]
            s = np.array(Y * k, np.int64)
            if curl_capped(s, m * k) != k: continue
            end, w, pmax = run(s, 400)
            for n in range(m * k, end):
                if pmax[n] == 1 and end - n > best[0]:
                    best = (end - n, m, k, "".join(map(str, Y)), n, "".join(map(str, w[:n])))
print(best)
