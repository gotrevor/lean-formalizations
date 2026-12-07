#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""The first interfering prefixes: X (|X| = f, ending in 3) such that X + U[:11] does not run the
funnel.  Print X, where the orbit first departs from U, and the witness that caused it."""
import sys, json
import numpy as np
from fuel import run
from sibling import curl_capped

U = [int(c) for c in json.load(open("funnels.json"))["U"][1:]]
for f in map(int, sys.argv[1:]):
    for code in range(1 << (f - 1)):
        X = [2 + ((code >> (f - 2 - i)) & 1) for i in range(f - 1)] + [3]
        s = np.array(X + U[:11], np.int64)
        end, w, _ = run(s, 400)
        x = list(w[:end])
        if x == X + U: continue
        d = next(i for i in range(len(X) + 11, len(x) + 1) if i == len(x) or x[i] != U[i - len(X)])
        c = curl_capped(w, d) if d < len(x) else curl_capped(w, d)
        ps = [p for p in range(1, d // c + 1) if all(w[d-1-i] == w[d-1-i-j*p] for j in range(1, c) for i in range(p))]
        print(f"f={f} X={''.join(map(str, X))} departs at U-offset {d - len(X)} (letter {x[d] if d < len(x) else 'death'} vs U {U[d - len(X)]}); curl {c} witness periods {ps}, span {c*min(ps)} reaching {c*min(ps) - (d - len(X))} into X")
