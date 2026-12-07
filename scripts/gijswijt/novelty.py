#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Copy vs novel letters.  A generated letter w[n] is a copy if w[n] = w[n-p] for the period p of
some top witness of w[:n] (a maximal power suffix), else novel.  Report novelty positions in the
funnel U's regeneration from its 11-letter seed, and novelty rates in long CNC orbits."""
import sys, json
import numpy as np
from fuel import run
from sibling import curl_capped

def classify(w, n0, end):
    nov = []
    for n in range(n0, end):
        c = curl_capped(w, n)
        ps = [p for p in range(1, n // c + 1)
              if all(w[n - 1 - i] == w[n - 1 - i - j * p] for j in range(1, c) for i in range(p))]
        if not any(w[n] == w[n - p] for p in ps): nov.append(n)
    return nov

FUN = json.load(open("funnels.json"))
U = [int(c) for c in FUN["U"]]
end, w, _ = run(np.array(U[:12], np.int64), 400)
nov = classify(w, 12, end)
print(f"U from its 12-letter seed (3+11): {end - 12} generated, {len(nov)} novel, at offsets {[n - 12 for n in nov]}")
print("novel letters:", "".join(str(w[n]) for n in nov))
for s in ["223223232223222322322232232322232223223222322323",
          "22322232322232223223222322232322232223223222322232232322232223223232223223222323"]:
    S = np.array([int(c) for c in s], np.int64); end, w, _ = run(S, 400)
    nov = classify(w, len(s), end)
    print(f"record n={len(s)} tail {end - len(s)}: {len(nov)} novel of {end - len(s)} ({len(nov)/(end-len(s)):.2f})")
