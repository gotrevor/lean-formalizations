#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Fractional triangle cover number tau* (= fractional arc-disjoint packing number nu*, LP duality).

HarmonicTriangle (y_T = 1/S(T) is a packing of value >= t^2/2) implies tau* >= t^2/2.
Usage: tri_cover.py FILES... [--budget]   (--budget: BudgetPacking value / (t^2/2))   (phi.py-style JSON lines with t, s, H): prints the worst tau*/t^2.
       --maxharm: the explicit packing sum_T 1/max_{a in T} tau(a), over t^2
       --pairarc: the arc-local bound max_i sum_{a in pair i} min(1, tau/in(head), tau/out(tail)), over t^2
       tri_cover.py search T X Y Z [--budget] --seed S --iters N   (anneal against the ratio)
"""
import sys, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import linprog
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def cover(H):
    """tau* = min sum_a w_a s.t. sum_{a in T} w_a >= 1 for each triangle T, w >= 0."""
    nv, arcs, tris = ph.arcs_and_triangles(H)
    if not tris: return 0.0
    used = sorted({a for T in tris for a in T}); idx = {a: i for i, a in enumerate(used)}
    M = np.zeros((len(tris), len(used)))
    for r, T in enumerate(tris):
        for a in T: M[r, idx[a]] = 1
    res = linprog(np.ones(len(used)), A_ub=-M, b_ub=-np.ones(len(tris)), bounds=(0, None), method="highs")
    return res.fun

def budget(H):
    """BudgetPacking: max sum_T y_T s.t. arc loads <= 1 and sum_T y_T S(T) <= tau, y >= 0."""
    nv, arcs, tris = ph.arcs_and_triangles(H)
    if not tris: return 0.0
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    used = sorted({a for T in tris for a in T}); idx = {a: i for i, a in enumerate(used)}
    M = np.zeros((len(used) + 1, len(tris)))
    for r, T in enumerate(tris):
        for a in T: M[idx[a], r] = 1
        M[-1, r] = c[list(T)].sum()
    b = np.ones(len(used) + 1); b[-1] = len(tris)
    res = linprog(-np.ones(len(tris)), A_ub=M, b_ub=b, bounds=(0, None), method="highs")
    return -res.fun

def maxharm(H):
    """MaxHarmonic: sum_T 1 / max_{a in T} tau(a), an explicit fractional packing (load <= 1 per arc)."""
    nv, arcs, tris = ph.arcs_and_triangles(H)
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    return float(sum(1 / c[list(T)].max() for T in tris))

def maxshare(H, t):
    """(MaxShare, MaxBudget) ratios: 2 tau / sum_T S/max  and  2 tau sum_T 1/max / (t^2 sum_T S/max)."""
    nv, arcs, tris = ph.arcs_and_triangles(H)
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    sm = sum(c[list(T)].sum() / c[list(T)].max() for T in tris); im = sum(1 / c[list(T)].max() for T in tris)
    return 2 * len(tris) / sm, 2 * len(tris) * im / (t * t * sm)

def pairarc(H):
    """PairArcBound: max over pairs i of sum_{a = p -> q in pair i} min(1, tau(a)/in(q), tau(a)/out(p)).
    Each term lower-bounds sum_{T ∋ a} 1/max, so this lower-bounds maxharm.  Returns (best, per-pair list)."""
    nv, arcs, tris = ph.arcs_and_triangles(H)
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    outd = np.zeros(nv); ind = np.zeros(nv)
    for (p, q) in arcs: outd[p] += 1; ind[q] += 1
    x, y, z = H[:3]; part = lambda v: 0 if v < x else 1 if v < x + y else 2
    s = [0.0, 0.0, 0.0]
    for a, (p, q) in enumerate(arcs):
        if c[a] > 0: s[part(p)] += min(1.0, c[a] / ind[q], c[a] / outd[p])
    return max(s), s

OBJ = cover

if __name__ == "__main__":
    if "--budget" in sys.argv: OBJ = budget
    if "--maxharm" in sys.argv: OBJ = maxharm
    if "--pairarc" in sys.argv: OBJ = lambda H: pairarc(H)[0]
    if sys.argv[1] == "search":   # search T X Y Z [--budget] --seed S --iters N: anneal against the ratio
        t, x, y, z = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 2000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        f = 2 if OBJ is budget else 1
        ph.OBJ = lambda H, t: OBJ(H) / t ** 2 * f
        best, H = ph.search(t, [x, y, z], iters, seed)
        HH = [x, y, z] + H[3:]
        print(json.dumps(dict(t=t, s=[x, y, z], ratio=round(OBJ(HH) / t ** 2 * f, 4), H=H[3:])))
        sys.exit(0)
    seen = set(); worst = None; n = 0
    for fn in [f for f in sys.argv[1:] if not f.startswith("--")]:
        for l in open(fn):
            if not l.startswith('{'): continue
            try: o = json.loads(l)
            except Exception: continue
            if not isinstance(o, dict) or not all(k in o for k in ("s", "H", "t")): continue
            H = tuple(o["s"]) + tuple(o["H"]); key = json.dumps(H)
            if key in seen: continue
            seen.add(key); t = o["t"]; s = list(H[:3])
            if max(s) - min(s) < t or not ph.is_cluster(H, t): continue
            n += 1; r = OBJ(H) / t ** 2 * (2 if OBJ is budget else 1)
            if worst is None or r < worst[0]: worst = (r, s, t, fn)
    print(json.dumps(dict(n=n, worst_cover_over_t2=round(worst[0], 4), at=worst[1], t=worst[2], file=worst[3])))
