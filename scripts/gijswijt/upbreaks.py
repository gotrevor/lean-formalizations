#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Anatomy of upward breaks of long copies (p >= 13).  After Y^2 ending at e (|Y| = p), the third
copy breaks at t with replay curl c2 > original c1.  Report, for the new top witness (period q,
exponent c2): q relative to p, and whether its span reaches before copy 2 (span > p + t)."""
import sys
import numpy as np
from collections import Counter
from fuel import run
from sibling import curl_capped

def top_witnesses(w, n, c):
    out = []
    for q in range(1, n // c + 1):
        if all(w[n - 1 - i] == w[n - 1 - i - j * q] for j in range(1, c) for i in range(q)):
            out.append(q)
    return out

C = Counter(); examples = {}
for m in range(1, int(sys.argv[1]) + 1):
    for k in (2, 3):
        for code in range(1 << m):
            Y = [2 + ((code >> (m - 1 - i)) & 1) for i in range(m)]
            s = np.array(Y * k, np.int64)
            if curl_capped(s, m * k) != k: continue
            end, w, _ = run(s, 400)
            for e in range(m * k, end):
                if curl_capped(w, e) != 2: continue
                for p in range(13, e // 2 + 1):
                    if any(w[e - 1 - i] != w[e - 1 - i - p] for i in range(p)): continue
                    t = 0
                    while e + t < end and t < p and w[e + t] == w[e - p + t]: t += 1
                    if t == p or e + t >= end: continue
                    c1, c2 = w[e - p + t], w[e + t]
                    if c2 <= c1: continue
                    n = e + t
                    qs = top_witnesses(w, n, c2)
                    q = min(qs)
                    rel = "q=p" if q == p else ("q<p" if q < p else "q>p")
                    reach = "reaches copy1" if c2 * q > p + t else "inside copy2+3"
                    key = (rel, reach, f"{c1}->{c2}")
                    C[key] += 1
                    examples.setdefault(key, (Y, k, e, p, t, q))
for key, v in C.most_common():
    print(v, key, "eg Y=%s k=%d e=%d p=%d t=%d q=%d" % ("".join(map(str, examples[key][0])), *examples[key][1:]))
