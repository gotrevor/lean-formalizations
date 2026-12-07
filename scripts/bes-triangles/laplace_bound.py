#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Laplacian dual for UniformVertexConjecture.

theta solves L theta = o - io (L = Laplacian of the underlying undirected graph, o/io = out/in-degree).
Then f(u -> v) = 1 + theta_v - theta_u is a circulation, and with alpha = theta - min theta,
beta = 1 - alpha it is a feasible unit-budget dual whenever osc(theta) = max - min <= 1, so
    3 * Psi_uniform  >=  t * (e - sum_arcs (theta_u - theta_v)^2)  =  t * (e - d^T L^+ d),   d = o - io.
Target: (9/2) t^3, i.e. e - d^T L^+ d >= (9/2) t^2.
Usage: laplace_bound.py anti|fx|scan FILES...   (scan: phi.py-style JSON lines with t, s, H)
       laplace_bound.py tri FILES... | trisearch T X Y Z   (the triangle circulation alone)
       laplace_bound.py mintri FILES... | mintrisearch T X Y Z    (MinTriangle ratio 2 tau / (t^2 min_T S(T)))
       add --local [--live] to either; --link for LinkLocal2 (2-local vertex averaging) for LocalHarmonic (part before the largest, every vertex)
       add --mins with --link: only vertices of a min-S triangle may be chosen
       add --vavg | --aavg [--avgmin] for vertex- or arc-averaged MinTriangle (best part, or the smallest part)
       add --harm to either for the HarmonicTriangle ratio sum_T 1/S(T) / (t^2/2)
"""
import sys, json, importlib.util, pathlib
import numpy as np
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def laplace(H):
    """Sum over strong components of (e_C - d_C^T L_C^+ d_C); osc = the largest in-component range.
    Arcs between components carry no circulation, so they are dropped (allowed: Psi is monotone)."""
    nv, arcs, _ = ph.arcs_and_triangles(H)
    comp = components(nv, arcs)
    th = np.zeros(nv); total = 0.0; osc = 0.0
    for c in set(comp):
        A = [(u, v) for u, v in arcs if comp[u] == c and comp[v] == c]
        if not A: continue
        vs = sorted({w for a in A for w in a}); loc = {w: i for i, w in enumerate(vs)}; m = len(vs)
        L = np.zeros((m, m)); d = np.zeros(m)
        for u, v in A:
            i, j = loc[u], loc[v]; L[i, i] += 1; L[j, j] += 1; L[i, j] -= 1; L[j, i] -= 1; d[i] += 1; d[j] -= 1
        x = np.linalg.pinv(L) @ d
        total += len(A) - float(sum((x[loc[u]] - x[loc[v]]) ** 2 for u, v in A))
        osc = max(osc, float(x.max() - x.min()))
        for w in vs: th[w] = x[loc[w]]
    return total, osc, th

def tri_value(H):
    """Value of the triangle circulation c(a) = #triangles through a: (sum c)^2 / sum c^2 = 9 tau^2 / sum tau(a)^2.
    A lower bound for laplace(H)[0], since e - d^T L^+ d = max over circulations c of (sum c)^2 / sum c^2."""
    _, arcs, tris = arcs_and_triangles_cached(H)
    if not tris: return 0.0
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    return float(c.sum() ** 2 / (c ** 2).sum())

def mintri_ratio(H, t):
    """2 tau / (t^2 min_T S(T)), S(T) = sum of the triangle counts of T's three arcs.  MinTriangle says >= 1."""
    _, arcs, tris = arcs_and_triangles_cached(H)
    if not tris: return 0.0
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    return 2 * len(tris) / (t * t * min(c[list(T)].sum() for T in tris))

def harm_ratio(H, t):
    """sum_T 1/S(T) / (t^2/2).  HarmonicTriangle says >= 1; it implies MinTriangle by averaging."""
    _, arcs, tris = arcs_and_triangles_cached(H)
    if not tris: return 0.0
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    return sum(1 / c[list(T)].sum() for T in tris) / (t * t / 2)

def local_ratio(H, t):
    """LocalHarmonic: with V_{i+1} a largest part, min over u in V_i of n_i h(u) / (t^2/2), where
    h(u) = sum over triangles T through u of 1/S(T).  Ties for largest: the best choice.  Conjecture: >= 1."""
    nv, arcs, tris = arcs_and_triangles_cached(H)
    s = list(H[:3]); part = [0] * s[0] + [1] * s[1] + [2] * s[2]
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    h = np.zeros(nv)
    for T in tris:
        S = c[list(T)].sum()
        for a in T: h[arcs[a][0]] += 1 / S
    best = 0.0
    for j in range(3):
        if s[j] != max(s): continue
        i = (j - 1) % 3
        if LIVE:   # exempt triangle-free vertices, scale by the number m_i of the rest
            hs = [h[v] for v in range(nv) if part[v] == i and h[v] > 0]
            best = max(best, len(hs) * min(hs) / (t * t / 2) if hs else 0.0)
        else:
            best = max(best, min(s[i] * h[v] for v in range(nv) if part[v] == i) / (t * t / 2))
    return best

def link_ratio(H, t, glob=False):
    """LinkLocal2: max over vertices u in a triangle of 2 L(u) tau(u) / (t^2 sum_{T ∋ u} S(T)), with the
    2-local lower bound L(u) = max(R(u), sum_{v in N+(u)} tau(v), sum_{w in N-(u)} tau(w)) <= tau, where
    R(u) = sum over link arcs v -> w (v in N+(u), w in N-(u)) of tau(v -> w).  glob=True uses tau itself
    (VertexMin).  Either >= 1 gives MinTriangle by averaging over the triangles at u."""
    nv, arcs, tris = arcs_and_triangles_cached(H)
    c = np.zeros(len(arcs)); tv = np.zeros(nv)
    for T in tris:
        for a in T: c[a] += 1; tv[arcs[a][0]] += 1
    sumS = np.zeros(nv); R = np.zeros(nv)
    for T in tris:
        S = c[list(T)].sum()
        for k, a in enumerate(T):
            u = arcs[a][0]; sumS[u] += S; R[u] += c[T[(k + 1) % 3]]
    outn = [[] for _ in range(nv)]; inn = [[] for _ in range(nv)]
    for (x, y) in arcs: outn[x].append(y); inn[y].append(x)
    L = np.full(nv, float(len(tris))) if glob else np.maximum(R, np.maximum(
        [sum(tv[y] for y in outn[u]) for u in range(nv)], [sum(tv[y] for y in inn[u]) for u in range(nv)]))
    r = [2 * L[u] * tv[u] / (t * t * sumS[u]) if tv[u] > 0 else np.inf for u in range(nv)]
    if MINS:  # only vertices of a min-S triangle (best choice)
        Ss = [c[list(T)].sum() for T in tris]; m = min(Ss)
        keep = {arcs[a][0] for T, S in zip(tris, Ss) if S == m for a in T}
        r = [r[u] if u in keep else np.inf for u in range(nv)]
    if PRE:   # every live vertex of the part before a largest part (best tie choice)
        s = list(H[:3]); part = [0] * s[0] + [1] * s[1] + [2] * s[2]; best = 0.0
        for j in range(3):
            if s[j] == max(s):
                i = (j - 1) % 3; best = max(best, min(r[u] for u in range(nv) if part[u] == i))
        return best if np.isfinite(best) else 9.0
    r = [x for x in r if np.isfinite(x)]
    return max(r) if r else 0.0

def avg_ratio(H, t):
    """Averaged MinTriangle: 2 tau / (t^2 E_mu S), mu = pick a live vertex (AVG = "v") or live arc (AVG = "a")
    of part i uniformly, then a uniform triangle through it.  Best part i, or the smallest part if
    AVGMIN (ties: best among them).  >= 1 gives MinTriangle."""
    nv, arcs, tris = arcs_and_triangles_cached(H)
    if not tris: return 0.0
    c = np.zeros(len(arcs))
    for T in tris:
        for a in T: c[a] += 1
    S = [c[list(T)].sum() for T in tris]; lam = 2 * len(tris) / (t * t)
    x, y, z = H[:3]; part = lambda v: 0 if v < x else 1 if v < x + y else 2
    n = list(H[:3]); best = 0.0
    for i in range(3):
        if AVGMIN and n[i] != min(n): continue
        sm = {}; ct = {}
        for T, s in zip(tris, S):
            for a in T:
                if part(arcs[a][0]) == i:
                    key = arcs[a][0] if AVG == "v" else a
                    sm[key] = sm.get(key, 0) + s; ct[key] = ct.get(key, 0) + 1
        best = max(best, lam / np.mean([sm[q] / ct[q] for q in sm]))
    return best

def objective():
    return avg_ratio if AVG else harm_ratio if HARM else local_ratio if LOCAL else mintri_ratio

def arcs_and_triangles_cached(H):
    return ph.arcs_and_triangles(H)

def components(nv, arcs):
    out = [[] for _ in range(nv)]
    for u, v in arcs: out[u].append(v)
    def reach(s):
        seen = {s}; st = [s]
        while st:
            for w in out[st.pop()]:
                if w not in seen: seen.add(w); st.append(w)
        return seen
    R = [reach(v) for v in range(nv)]
    comp = [-1] * nv; k = 0
    for v in range(nv):
        if comp[v] < 0:
            for w in range(nv):
                if w in R[v] and v in R[w]: comp[w] = k
            k += 1
    return comp

HARM = "--harm" in sys.argv
LIVE = "--live" in sys.argv
LOCAL = "--local" in sys.argv
PRE = "--pre" in sys.argv
MINS = "--mins" in sys.argv
AVG = "v" if "--vavg" in sys.argv else "a" if "--aavg" in sys.argv else None
AVGMIN = "--avgmin" in sys.argv
if "--link" in sys.argv:
    LOCAL = True; local_ratio = link_ratio

if __name__ == "__main__":
    if sys.argv[1] in ("anti", "fx"):
        H = ph.anti234() if sys.argv[1] == "anti" else ph.fx_t2_p3()
        val, osc, th = laplace(H)
        print(json.dumps(dict(e_minus_energy=val, osc=osc, target=4.5 * 4, uniform_f=3 * ph.psi4(H, 2, True, mean=True) / 2,
                              theta=np.round(th - th.min(), 4).tolist())))
    elif sys.argv[1] == "tri":
        seen = set(); worst = None; n = 0
        for fn in [f for f in sys.argv[2:] if not f.startswith("--")]:
            for l in open(fn):
                if not l.startswith('{'): continue
                o = json.loads(l); H = tuple(o["s"]) + tuple(o["H"]); t = o["t"]
                if json.dumps(H) in seen: continue
                seen.add(json.dumps(H)); n += 1
                r = tri_value(H) / (4.5 * t * t)
                if worst is None or r < worst[0]: worst = (r, H[:3], t)
        print(json.dumps(dict(n=n, worst_ratio=round(worst[0], 4), at=worst[1], t=worst[2])))
    elif sys.argv[1] == "mintri":
        seen = set(); worst = None; n = 0
        for fn in [f for f in sys.argv[2:] if not f.startswith("--")]:
            for l in open(fn):
                if not l.startswith('{'): continue
                o = json.loads(l); H = tuple(o["s"]) + tuple(o["H"]); t = o["t"]
                if json.dumps(H) in seen: continue
                seen.add(json.dumps(H)); n += 1
                r = objective()(H, t)
                if worst is None or r < worst[0]: worst = (r, H[:3], t)
        print(json.dumps(dict(n=n, worst_ratio=round(worst[0], 4), at=worst[1], t=worst[2])))
    elif sys.argv[1] == "mintrisearch":
        t, x, y, z = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 4000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        ph.OBJ = lambda H, t: objective()(H, t)
        best, H = ph.search(t, [x, y, z], iters, seed)
        HH = [x, y, z] + H[3:]
        print(json.dumps(dict(t=t, s=[x, y, z], ratio=round(objective()(HH, t), 4), tau=len(ph.arcs_and_triangles(HH)[2]), H=H[3:])))
    elif sys.argv[1] == "trisearch":
        t, x, y, z = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 4000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        ph.OBJ = lambda H, t: tri_value(H)
        best, H = ph.search(t, [x, y, z], iters, seed)
        HH = [x, y, z] + H[3:]
        print(json.dumps(dict(t=t, s=[x, y, z], tri=round(tri_value(HH), 4), spec=round(laplace(HH)[0], 4),
                              ratio=round(tri_value(HH) / (4.5 * t * t), 4), H=H[3:])))
    elif sys.argv[1] == "search":                   # anneal a cluster minimising the spectral value
        t, x, y, z = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 4000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        ph.OBJ = lambda H, t: laplace(H)[0]
        best, H = ph.search(t, [x, y, z], iters, seed)
        HH = [x, y, z] + H[3:]; val, osc, _ = laplace(HH)
        print(json.dumps(dict(t=t, s=[x, y, z], spec=round(val, 4), ratio=round(val / (4.5 * t * t), 4), osc=round(osc, 4), H=H[3:])))
    else:
        seen = set(); worst = None; bad_osc = 0; n = 0
        for fn in [f for f in sys.argv[2:] if not f.startswith("--")]:
            for l in open(fn):
                if not l.startswith('{'): continue
                o = json.loads(l); H = tuple(o["s"]) + tuple(o["H"]); t = o["t"]
                if json.dumps(H) in seen: continue
                seen.add(json.dumps(H)); n += 1
                val, osc, _ = laplace(H); r = val / (4.5 * t * t)
                if osc > 1 + 1e-9: bad_osc += 1
                if worst is None or r < worst[0]: worst = (r, H[:3], t, osc, val)
        print(json.dumps(dict(n=n, osc_over_1=bad_osc, worst_ratio=round(worst[0], 4), at=worst[1], t=worst[2], osc=round(worst[3], 4))))
