#!/usr/bin/env -S uv run --quiet python3
"""Perfect-power-prefix events: steps m where every maximal curling witness of w[:m] covers the
whole prefix (w[:m] = Y^k, k = curl).  Prints, per start, tail length, and events (m, k, |Y|)."""
import sys

def witnesses(w):
    n = len(w); best = 1; ws = []
    for p in range(1, n // 2 + 1):
        k = 1
        while (k + 1) * p <= n and w[n-(k+1)*p:n-k*p] == w[n-p:]:
            k += 1
        if k > best: best = k; ws = [(k, p)]
        elif k == best and k >= 2: ws.append((k, p))
    return best, ws

def run(s):
    w = list(s); ev = []; minD = None
    while True:
        k, ws = witnesses(w)
        if k == 1 or k >= 4: break
        D = max(len(w) - kk * p for kk, p in ws)
        minD = D if minD is None else min(minD, D)
        if D == 0: ev.append((len(w), k, min(p for kk, p in ws)))
        w.append(k)
    return len(w) - len(s), minD, ev

for s in sys.argv[1:]:
    t, d, ev = run([int(c) for c in s])
    print(len(s), "tail", t, "min slack", d, "events", ev[:6])
