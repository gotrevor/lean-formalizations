#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Case B chains.  Along an orbit, every step m has maximal witnesses Y^k (k = curl) occupying
w[m-k|Y|:m]; call d = m-k|Y| its anchor.  Case B of the shift dichotomy needs one anchor reused
infinitely often.  For long power-start orbits, report the anchors reused most, with (m, |Y|, k)."""
import sys
import numpy as np
from collections import defaultdict
from fuel import run
from sibling import curl_capped

def witnesses(w, m):
    c = curl_capped(w, m)
    out = []
    if c < 2 or c >= 4: return c, out
    for p in range(1, m // c + 1):
        if all(w[m - 1 - i] == w[m - 1 - i - j * p] for j in range(1, c) for i in range(p)):
            out.append((m - c * p, p))
    return c, out

def chains(Y, k):
    s = np.array(Y * k, np.int64)
    end, w, _ = run(s, 400)
    anchors = defaultdict(list)
    for m in range(len(s), end):
        c, ws = witnesses(w, m)
        for d, p in ws:
            anchors[d].append((m, p, c))
    return end - len(s), anchors

if __name__ == "__main__":
    for spec in sys.argv[1:]:
        Ys, k = spec.split(":")
        tail, anchors = chains([int(x) for x in Ys], int(k))
        top = sorted(anchors.items(), key=lambda kv: -len(kv[1]))[:6]
        print(f"Y={Ys} k={k} tail={tail}")
        for d, lst in top:
            print(f"  anchor {d}: {len(lst)} uses  " + " ".join(f"m{m}/p{p}/k{c}" for m, p, c in lst))
