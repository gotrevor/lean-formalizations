#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""How CNC copies break.  After every exact-square event w[a:a+2p] = Y^2 (a maximal witness), the
orbit either copies Y a third time or breaks at the first t with w[a+2p+t] != w[a+p+t].  Classify
breaks: 'up' (replay curl > original: a new square straddles the copy boundary), 'down' (original
letter leaned on context before the anchor), 'death' (orbit ends first).  Tallied by period band."""
import sys
import numpy as np
from collections import Counter
from fuel import run
from sibling import curl_capped

def tally(m, k, C):
    for code in range(1 << m):
        Y = [2 + ((code >> (m - 1 - i)) & 1) for i in range(m)]
        s = np.array(Y * k, np.int64)
        if curl_capped(s, m * k) != k: continue
        end, w, _ = run(s, 400)
        for e in range(m * k, end):
            if curl_capped(w, e) != 2: continue
            for p in range(1, e // 2 + 1):
                if any(w[e - 1 - i] != w[e - 1 - i - p] for i in range(p)): continue
                a = e - 2 * p
                band = "p<=4" if p <= 4 else ("p5-12" if p <= 12 else "p>=13")
                t = 0
                while e + t < end and w[e + t] == w[e - p + t] and t < p: t += 1
                if t == p: C[(band, "copied")] += 1; continue
                if e + t >= end: C[(band, "death")] += 1; continue
                c1, c2 = w[e - p + t], w[e + t]
                C[(band, "up" if c2 > c1 else "down")] += 1

C = Counter()
for m in range(1, int(sys.argv[1]) + 1):
    for k in (2, 3): tally(m, k, C)
for band in ("p<=4", "p5-12", "p>=13"):
    print(band, {o: C[(band, o)] for o in ("copied", "up", "down", "death")})
