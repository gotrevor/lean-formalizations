#!/usr/bin/env -S uv run --quiet --with ortools --with numpy --with scipy python3
"""TripleLemma probe for the integer cover bound IntCoverT2.

Deleting one vertex from each part turns a t-cluster into a (t-1)-cluster.  So IntCoverT2 (every
triangle cover F has |F| >= t^2) follows by induction if every cover F meets at least 2t - 1 arcs at
some transversal triple (v0, v1, v2).  This solves, by CP-SAT,
    M(G) = min over covers F of max over transversals of |F at the triple|,
and compares it with 2t - 1.  It also reports the integer cover number.
Usage: triple_lemma.py FILES...   (phi.py-style JSON lines with t, s, H; balanced clusters included)
       triple_lemma.py check      (controls: K(t,t,2t), K(t,t,t), anti234)
       triple_lemma.py vertex FILES...  (VertexCount: some part has every tau(v) >= t_{j-1}t_j; best n_j t_{j-1}t_j/t^3)
       triple_lemma.py sigma FILES... | sigma random N SEED [--part]   (SlackCover: cover >= min_j sum_{V_j} sigma,
                                  sigma_v = deg(v) - |V_next|; random mode samples graphs with sigma >= 0;
                                  --part: PartCover, cover >= min_j t_j t_{j+1} with t_j = min_{V_j} sigma;
                                  --count: PartCount, triangles >= t_0 t_1 t_2)
"""
import sys, json, itertools, importlib.util, pathlib
from ortools.sat.python import cp_model
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def solve(H, triple=True):
    """Min over covers of the max transversal incidence (triple=True), or the integer cover number."""
    nv, arcs, tris = ph.arcs_and_triangles(H)
    if not tris: return 0
    x, y, z = H[:3]
    m = cp_model.CpModel()
    f = [m.NewBoolVar(f"f{a}") for a in range(len(arcs))]
    for T in tris: m.AddBoolOr([f[a] for a in T])
    if not triple:
        m.Minimize(sum(f))
    else:
        at = [[] for _ in range(nv)]; aidx = {}
        for a, (p, q) in enumerate(arcs):
            at[p].append(f[a]); at[q].append(f[a]); aidx[(p, q)] = a
        M = m.NewIntVar(0, len(arcs), "M")
        for i, j, k in itertools.product(range(x), range(x, x + y), range(x + y, x + y + z)):
            inc = sum(at[i]) + sum(at[j]) + sum(at[k])
            for p, q in ((i, j), (j, k), (k, i)):
                if (p, q) in aidx: inc -= f[aidx[(p, q)]]
            m.Add(inc <= M)
        m.Minimize(M)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 60; s.parameters.num_workers = 4
    r = s.Solve(m)
    assert r == cp_model.OPTIMAL, r
    return int(s.ObjectiveValue())

def sigma_min(H):
    """min_j sum_{v in V_j} (deg(v) - |V_{j+1}|), and whether every sigma_v >= 0."""
    x, y, z, e01, e12, e20 = H
    sz = [x, y, z]; E = [e01, e12, e20]
    out = lambda i, u: sum(E[i][u])
    inn = lambda i, u: sum(E[(i - 1) % 3][w][u] for w in range(sz[(i - 1) % 3]))
    sig = [[out(i, u) + inn(i, u) - sz[(i + 1) % 3] for u in range(sz[i])] for i in range(3)]
    if COUNT:  # PartCount: t_j = min slack on V_j, bound t_0 t_1 t_2 on the triangle count
        tj = [min(r) for r in sig]
        return tj[0] * tj[1] * tj[2], all(v >= 0 for v in tj)
    if PART:   # PartCover: t_j = min slack on V_j, bound min_j t_j t_{j+1}
        tj = [min(r) for r in sig]
        return min(tj[j] * tj[(j + 1) % 3] for j in range(3)), all(v >= 0 for v in tj)
    return min(sum(r) for r in sig), all(v >= 0 for r in sig for v in r)

PART = "--part" in sys.argv
COUNT = "--count" in sys.argv

def vertex_count(H):
    """VertexCount: parts j where every v in V_j lies in >= t_{j-1} t_j triangles (t_j = min slack on V_j).
    Returns (valid parts, [n_j t_{j-1} t_j])."""
    x, y, z, e01, e12, e20 = H
    sz = [x, y, z]; E = [e01, e12, e20]
    out = lambda i, u: sum(E[i][u])
    inn = lambda i, u: sum(E[(i - 1) % 3][w][u] for w in range(sz[(i - 1) % 3]))
    tj = [min(out(i, u) + inn(i, u) - sz[(i + 1) % 3] for u in range(sz[i])) for i in range(3)]
    tv = [[0] * sz[i] for i in range(3)]
    for a, b, c in itertools.product(range(x), range(y), range(z)):
        if e01[a][b] and e12[b][c] and e20[c][a]: tv[0][a] += 1; tv[1][b] += 1; tv[2][c] += 1
    valid = [j for j in range(3) if all(v >= tj[(j - 1) % 3] * tj[j] for v in tv[j])]
    return valid, [sz[j] * tj[(j - 1) % 3] * tj[j] for j in range(3)]

def K(a, b, c):
    return (a, b, c, [[1] * b for _ in range(a)], [[1] * c for _ in range(b)], [[1] * a for _ in range(c)])

if __name__ == "__main__":
    if sys.argv[1] == "check":
        for t in (1, 2, 3):
            for H in (K(t, t, 2 * t), K(t, t, t)):
                print(t, H[:3], "triple", solve(H), "2t-1", 2 * t - 1, "cover", solve(H, False))
        print(2, "anti234", "triple", solve(ph.anti234()), "2t-1", 3, "cover", solve(ph.anti234(), False))
        sys.exit(0)
    if sys.argv[1] == "vertex":   # vertex FILES: VertexCount validity, and best n_j t_{j-1} t_j / t^3 on unbalanced clusters
        nfail = 0; worst = None; n = 0
        for fn in sys.argv[2:]:
            for l in open(fn):
                if not l.startswith('{'): continue
                try: o = json.loads(l)
                except Exception: continue
                if not isinstance(o, dict) or not all(k in o for k in ("s", "H", "t")): continue
                H = tuple(o["s"]) + tuple(o["H"]); t = o["t"]
                if not ph.is_cluster(H, t): continue
                n += 1; valid, val = vertex_count(H)
                if not valid: nfail += 1; continue
                if max(H[:3]) - min(H[:3]) < t: continue
                r = max(val[j] for j in valid) / t ** 3
                if worst is None or r < worst[0]: worst = (r, list(H[:3]), t, fn)
        print(json.dumps(dict(n=n, vertexcount_fails=nfail, worst_unbalanced_ratio=worst)))
        sys.exit(0)
    if sys.argv[1] == "sigma":
        import random
        def report(H, tag):
            phi, ok = sigma_min(H)
            if not ok: return None
            c = len(ph.arcs_and_triangles(H)[2]) if COUNT else solve(H, False)
            if c < phi: print(json.dumps(dict(cover=c, phi=phi, s=list(H[:3]), H=list(H[3:]), src=tag)), flush=True)
            return c - phi
        gaps = []
        if sys.argv[2] == "random":
            N, seed = int(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed)
            for _ in range(N):
                sz = [rnd.randint(1, 5) for _ in range(3)]; p = rnd.uniform(0.5, 1.0)
                E = [[[int(rnd.random() < p) for _ in range(sz[(i + 1) % 3])] for _ in range(sz[i])] for i in range(3)]
                g = report(tuple(sz) + tuple(E), "random")
                if g is not None: gaps.append(g)
        else:
            for fn in [f for f in sys.argv[2:] if not f.startswith("--")]:
                for l in open(fn):
                    if not l.startswith('{'): continue
                    try: o = json.loads(l)
                    except Exception: continue
                    if not isinstance(o, dict) or not all(k in o for k in ("s", "H", "t")): continue
                    g = report(tuple(o["s"]) + tuple(o["H"]), fn)
                    if g is not None: gaps.append(g)
        print(json.dumps(dict(n=len(gaps), min_gap=min(gaps))))
        sys.exit(0)
    seen = set(); worst = None; n = 0
    for fn in sys.argv[1:]:
        for l in open(fn):
            if not l.startswith('{'): continue
            try: o = json.loads(l)
            except Exception: continue
            if not isinstance(o, dict) or not all(k in o for k in ("s", "H", "t")): continue
            H = tuple(o["s"]) + tuple(o["H"]); key = json.dumps(H)
            if key in seen or not ph.is_cluster(H, o["t"]): continue
            seen.add(key); t = o["t"]; n += 1
            gap = solve(H) - (2 * t - 1)
            if worst is None or gap < worst[0]: worst = (gap, H[:3], t, fn)
            if gap < 0: print(json.dumps(dict(gap=gap, t=t, s=list(H[:3]), H=list(H[3:]), file=fn)), flush=True)
    print(json.dumps(dict(n=n, worst_gap=worst[0], at=worst[1], t=worst[2], file=worst[3])))
