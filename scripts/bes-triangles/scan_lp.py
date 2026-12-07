#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Scan the edge-type LP lower bound over cluster cells.
dir (default): all (x, y, z) with x <= XMAX, z <= ZMAX, x + t <= y <= YMAX.
--any: every t-unbalanced (x, y, z) with all sizes <= YMAX (anti cells included).
Prints each cell and a summary line with the minimum and fxMin(t).
Usage: scan_lp.py T XMAX ZMAX YMAX [--any]"""
import sys, json, importlib.util, pathlib
spec = importlib.util.spec_from_file_location("lp_edge", pathlib.Path(__file__).with_name("lp_edge.py"))
le = importlib.util.module_from_spec(spec); spec.loader.exec_module(le)
t, xmax, zmax, ymax = map(int, sys.argv[1:5]); anyd = "--any" in sys.argv
fx = min(p * max(t * t, (p + t) * (2 * t - p)) for p in range(t, 2 * t + 1))
rows = []
for x in range(t, (ymax if anyd else xmax) + 1):
    for y in range(t, ymax + 1):
        for z in range(t, (ymax if anyd else zmax) + 1):
            if anyd and max(x, y, z) - min(x, y, z) < t: continue
            if not anyd and y < x + t: continue
            r = le.solve(t, [x, y, z]); rows.append(r); print(json.dumps(r), flush=True)
lp = [r for r in rows if "lp" in r]
b = min(lp, key=lambda r: r["lp"])
print(json.dumps(dict(summary=True, t=t, mode="any" if anyd else "dir", cells=len(rows), min_lp=b["lp"], at=b["s"],
                      fxMin=fx, below_fx=[r["s"] for r in lp if r["lp"] < fx - 1e-6])))
