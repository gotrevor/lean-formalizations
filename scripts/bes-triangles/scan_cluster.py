#!/usr/bin/env -S uv run --quiet --with ortools python3
"""Scan cluster sizes for given t; print the best g found and whether every cell was proven.
Usage: scan_cluster.py T XMAX ZMAX YSLACK [--time SEC]"""
import sys, json, argparse, importlib.util, pathlib
spec = importlib.util.spec_from_file_location("cluster", pathlib.Path(__file__).with_name("cluster.py"))
cl = importlib.util.module_from_spec(spec); spec.loader.exec_module(cl)
ap = argparse.ArgumentParser(); ap.add_argument("t", type=int); ap.add_argument("xmax", type=int); ap.add_argument("zmax", type=int); ap.add_argument("yslack", type=int); ap.add_argument("--time", type=float, default=20); ap.add_argument("--any", action="store_true"); ap.add_argument("--ymax", type=int, default=0)
a = ap.parse_args()
fx = min(p * max(a.t**2, (p + a.t) * (2 * a.t - p)) for p in range(a.t, 2 * a.t + 1))
rows = []
for x in range(1, a.xmax + 1):
    ys = range(1, a.ymax + 1) if a.any else range(x + a.t, x + a.t + a.yslack + 1)
    for y in ys:
        for z in range(1, a.zmax + 1):
            r = cl.solve(a.t, x, y, z, a.time, workers=10, any_dir=a.any)
            if r["status"] == "INFEASIBLE_SIZES": continue
            rows.append(r); print(json.dumps(r), flush=True)
best = min(r["best"] for r in rows if "best" in r)
print(json.dumps(dict(t=a.t, best=best, fx_cluster=fx, all_proven=all(r["status"] == "OPTIMAL" for r in rows),
                      unproven=[(r["x"], r["y"], r["z"], r.get("best"), r.get("bound")) for r in rows if r["status"] != "OPTIMAL"])))
