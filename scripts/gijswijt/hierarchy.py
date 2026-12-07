#!/usr/bin/env -S uv run --quiet python3
"""Hierarchy of near-prefix power events in an orbit: steps m where some maximal witness of w[:m]
starts within the start S (slack D(m) < |S|), with (m, k, period).  Shows the nested Y_i."""
import sys
from events import witnesses

def run(s):
    w = list(s); out = []
    while True:
        k, ws = witnesses(w)
        if k == 1 or k >= 4: break
        reach = [(len(w) - kk * p, p) for kk, p in ws]
        dmin = min(r for r, _ in reach)
        if dmin < len(s):
            out.append((len(w), k, [p for r, p in reach if r < len(s)], dmin))
        w.append(k)
    return len(w) - len(s), out, w

for s in sys.argv[1:]:
    t, out, w = run([int(c) for c in s])
    print("start", len(s), "tail", t)
    for m, k, ps, d in out: print("   m", m, "k", k, "periods", ps, "slack", d)
