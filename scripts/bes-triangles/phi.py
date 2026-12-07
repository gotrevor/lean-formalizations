#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Circulation bound Phi(G) <= tau(G) for a cyclic cluster, and a local search that minimises it.

Every arc u -> v (u in V_i, v in V_{i+1}) lies in tau(uv) >= t + m(u) - m(v) triangles (Fang-Xu
(4.2)), m = missing out-neighbours.  Summing against a circulation f >= 0 kills the m terms:
    sum_T f(T) = sum_a f(a) tau(a) >= t |f|,   so   tau >= t |f| / max_T f(T).
LP duality: Phi(G) = max { t|f| : f circulation, f(T) <= 1 for all triangles T }
                   = min { sum_T y_T : y >= 0, every directed cycle C has load y(C) >= t|C| },
where y(a) = sum_{T contains a} y_T.  We solve the min form: y_T >= 0, potentials p free,
y(a) - p(u) + p(v) >= t for every arc.

Usage:
  phi.py check                         controls: anti234 (12) and the t=2, p=3 Fang-Xu cluster (15)
  phi.py search T X Y Z [--iters N] [--seed S] [--psi|--psimean]   minimise Phi (or Psi) over a cell
"""
import sys, json, itertools, random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def arcs_and_triangles(H):
    x, y, z, e01, e12, e20 = H
    s = [x, y, z]
    E = [e01, e12, e20]
    vid = lambda i, u: sum(s[:i]) + u
    arcs = []
    for i in range(3):
        for u in range(s[i]):
            for v in range(s[(i + 1) % 3]):
                if E[i][u][v]:
                    arcs.append((vid(i, u), vid((i + 1) % 3, v)))
    aidx = {a: k for k, a in enumerate(arcs)}
    tris = []
    for a, b, c in itertools.product(range(x), range(y), range(z)):
        if e01[a][b] and e12[b][c] and e20[c][a]:
            tris.append((aidx[(vid(0, a), vid(1, b))], aidx[(vid(1, b), vid(2, c))], aidx[(vid(2, c), vid(0, a))]))
    return sum(s), arcs, tris

def phi(H, t):
    nv, arcs, tris = arcs_and_triangles(H)
    nT = len(tris); n = nT + nv
    A = lil_matrix((len(arcs), n))
    for k, T in enumerate(tris):
        for a in T:
            A[a, k] -= 1                     # -(y(a)) + p(u) - p(v) <= -t
    for a, (u, v) in enumerate(arcs):
        A[a, nT + u] += 1; A[a, nT + v] -= 1
    c = np.concatenate([np.ones(nT), np.zeros(nv)])
    r = linprog(c, A_ub=A.tocsr(), b_ub=-t * np.ones(len(arcs)),
                bounds=[(0, None)] * nT + [(None, None)] * nv, method="highs")
    return (r.fun if r.status == 0 else float("inf")), nT

def psi(H, t, mode="max"):
    """Psi(D) = min_p max_i sum_{class-i arcs} (t + p(u) - p(v))_+  (<= Phi: a triangle-free relaxation).
    mode "mean": min_p (1/3) sum over all arcs instead."""
    nv, arcs, _ = arcs_and_triangles(H)
    x, y, z = H[:3]
    cls = lambda u: 0 if u < x else 1 if u < x + y else 2
    na = len(arcs); n = nv + na + 1           # p, z_a, M
    A = lil_matrix((na + 3, n)); b = np.zeros(na + 3)
    for k, (u, v) in enumerate(arcs):         # p(u) - p(v) - z_a <= -t
        A[k, u] = 1; A[k, v] = -1; A[k, nv + k] = -1; b[k] = -t
    for i in range(3):                        # sum_{class i} z_a - M <= 0
        for k, (u, v) in enumerate(arcs):
            if cls(u) == i: A[na + i, nv + k] = 1
        A[na + i, n - 1] = -1
    if mode == "mean":
        c = np.concatenate([np.zeros(nv), np.ones(na) / 3, [0]]); A = A[:na]; b = b[:na]
    else:
        c = np.zeros(n); c[-1] = 1
    r = linprog(c, A_ub=A.tocsr(), b_ub=b, bounds=[(None, None)] * nv + [(0, None)] * (na + 1), method="highs")
    return r.fun

def psi2(H, t):
    """Psi2 = min sum_{class-0 arcs} z  over circulations z >= 0 vanishing on triangle-free arcs with
    z(a) >= t + p(u) - p(v).  The arc-load function of any fractional cycle cover is such a z, so
    Psi <= Psi2 <= Phi."""
    nv, arcs, tris = arcs_and_triangles(H)
    x = H[0]; na = len(arcs); n = na + nv
    intri = np.zeros(na, dtype=bool)
    for T in tris:
        for a in T: intri[a] = True
    A = lil_matrix((na, n)); b = -t * np.ones(na)
    for k, (u, v) in enumerate(arcs):
        A[k, k] = -1; A[k, na + u] = 1; A[k, na + v] = -1
    Aeq = lil_matrix((nv, n))
    for k, (u, v) in enumerate(arcs):
        Aeq[u, k] += 1; Aeq[v, k] -= 1
    c = np.zeros(n)
    for k, (u, v) in enumerate(arcs):
        if u < x: c[k] = 1
    bounds = [(0, None) if intri[k] else (0, 0) for k in range(na)] + [(None, None)] * nv
    r = linprog(c, A_ub=A.tocsr(), b_ub=b, A_eq=Aeq.tocsr(), b_eq=np.zeros(nv), bounds=bounds, method="highs")
    return r.fun if r.status == 0 else float("inf")

def psi4(H, t, all_arcs=False, classes=(0, 1, 2), ret_p=False, mean=False):
    """Psi4 = min_p max_i sum_{x in V_i} max(in_x, out_x), in_x = sum over in-arcs (t + p(w) - p(x))_+,
    out_x likewise; arcs in no triangle force p(head) >= p(tail) + t.  Psi <= Psi4 <= Phi, since the
    triangle load Y(x) dominates both and Phi = sum_{x in V_i} Y(x) for every i."""
    nv, arcs, tris = arcs_and_triangles(H)
    x0, y0, _ = H[:3]; part = lambda v: 0 if v < x0 else 1 if v < x0 + y0 else 2
    na = len(arcs); intri = np.zeros(na, dtype=bool)
    for T in tris:
        for a in T: intri[a] = True
    if all_arcs: intri[:] = True      # Psi5: no triangle information at all
    # vars: p (nv), q_a (na) >= (t + p(u) - p(v))_+, Z_x (nv), M
    n = nv + na + nv + 1; rows = []; b = []
    def row(d, rhs):
        r = {}
        for k, v in d: r[k] = r.get(k, 0) + v
        rows.append(r); b.append(rhs)
    for k, (u, v) in enumerate(arcs):
        if intri[k]: row([(u, 1), (v, -1), (nv + k, -1)], -t)     # p(u) - p(v) - q <= -t
        else: row([(u, 1), (v, -1)], -t)                           # p(v) >= p(u) + t
    for xv in range(nv):
        row([(nv + k, 1) for k, (u, v) in enumerate(arcs) if v == xv and intri[k]] + [(nv + na + xv, -1)], 0)
        row([(nv + k, 1) for k, (u, v) in enumerate(arcs) if u == xv and intri[k]] + [(nv + na + xv, -1)], 0)
    for i in classes:                 # dropping class U = forcing lambda_U = 0 in the dual
        row([(nv + na + xv, 1) for xv in range(nv) if part(xv) == i] + [(n - 1, -1)], 0)
    A = lil_matrix((len(rows), n))
    for ri, r in enumerate(rows):
        for k, v in r.items(): A[ri, k] = v
    c = np.zeros(n); c[-1] = 1
    if mean:                          # equal lambda on the kept classes: minimise their average sum
        A = A.tolil()[:len(rows) - len(classes)]; b = b[:len(rows) - len(classes)]
        c = np.zeros(n)
        for xv in range(nv):
            if part(xv) in classes: c[nv + na + xv] = 1 / len(classes)
    res = linprog(c, A_ub=A.tocsr(), b_ub=np.array(b, dtype=float), bounds=[(None, None)] * nv + [(0, None)] * (na + nv + 1), method="highs")
    if ret_p: return res.fun, res.x[:nv]
    return res.fun if res.status == 0 else float("inf")

def is_cluster(H, t):
    x, y, z, e01, e12, e20 = H
    return all(sum(e01[i]) + sum(e20[k][i] for k in range(z)) >= y + t for i in range(x)) and \
           all(sum(e01[i][j] for i in range(x)) + sum(e12[j]) >= z + t for j in range(y)) and \
           all(sum(e12[j][k] for j in range(y)) + sum(e20[k]) >= x + t for k in range(z))

def anti234():
    return (2, 3, 4, [[1] * 3 for _ in range(2)], [[1] * 4 for _ in range(3)],
            [[1 if i == (1 if k < 2 else 0) else 0 for i in range(2)] for k in range(4)])

def fx_t2_p3():
    # X(3) complete to Y(5), Z(2); Y-Z: each Y vertex 1 neighbour, Z vertices get >= 2 (e(H) = 5)
    e12 = [[1, 0], [0, 1], [1, 0], [0, 1], [1, 0]]
    return (3, 5, 2, [[1] * 5 for _ in range(3)], e12, [[1] * 3 for _ in range(2)])

OBJ = phi

def search(t, s, iters, seed):
    rng = random.Random(seed)
    x, y, z = s
    full = lambda r, c: [[1] * c for _ in range(r)]
    H = [x, y, z, full(x, y), full(y, z), full(z, x)]
    best = OBJ(H, t); best = best[0] if isinstance(best, tuple) else best; cur = best; bestH = json.loads(json.dumps(H))
    shapes = [(x, y), (y, z), (z, x)]
    for it in range(iters):
        i = rng.randrange(3); r, c = shapes[i]
        u, v = rng.randrange(r), rng.randrange(c)
        H[3 + i][u][v] ^= 1
        if not is_cluster(H, t):
            H[3 + i][u][v] ^= 1; continue
        val = OBJ(H, t); val = val[0] if isinstance(val, tuple) else val
        temp = max(0.02, 1.5 * (1 - it / iters))
        if val <= cur or rng.random() < np.exp((cur - val) / temp):
            cur = val
            if val < best - 1e-9:
                best = val; bestH = json.loads(json.dumps(H))
        else:
            H[3 + i][u][v] ^= 1
    return best, bestH

if __name__ == "__main__":
    if sys.argv[1] == "check":
        print(json.dumps(dict(anti234=phi(anti234(), 2), fx_t2_p3=phi(fx_t2_p3(), 2),
                              psi_anti234=psi(anti234(), 2), psi_fx=psi(fx_t2_p3(), 2), psimean_anti234=psi(anti234(), 2, "mean"), psi2_anti234=psi2(anti234(), 2), psi4_anti234=psi4(anti234(), 2),
                              clusters=[is_cluster(anti234(), 2), is_cluster(fx_t2_p3(), 2)])))
    else:
        t, x, y, z = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 3000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        if "--psi" in sys.argv: OBJ = psi
        if "--psi2" in sys.argv: OBJ = psi2
        if "--psi4" in sys.argv: OBJ = psi4
        if "--psi5" in sys.argv: OBJ = lambda H, t: psi4(H, t, True)
        if "--psi5two" in sys.argv: OBJ = lambda H, t: max(psi4(H, t, True, c) for c in ((1, 2), (0, 2), (0, 1)))
        def drop(H, t, pick):         # Psi5 with lambda = 0 on the class(es) a size rule picks
            sz = H[:3]; m = pick(sz)
            return max(psi4(H, t, True, tuple(i for i in range(3) if i != U)) for U in range(3) if sz[U] == m)
        def drop_dense(H, t):         # Psi5 with lambda = 0 on the class of largest incident arc density
            sz = H[:3]; d = [sum(map(sum, H[3 + i])) / (sz[i] * sz[(i + 1) % 3]) for i in range(3)]
            inc = [d[(i - 1) % 3] + d[i] for i in range(3)]; m = max(inc)
            return max(psi4(H, t, True, tuple(i for i in range(3) if i != U)) for U in range(3) if inc[U] > m - 1e-9)
        def drop_dense_mean(H, t):    # as drop_dense, but lambda = 1/2 on each kept class
            sz = H[:3]; d = [sum(map(sum, H[3 + i])) / (sz[i] * sz[(i + 1) % 3]) for i in range(3)]
            inc = [d[(i - 1) % 3] + d[i] for i in range(3)]; m = max(inc)
            return max(psi4(H, t, True, tuple(i for i in range(3) if i != U), mean=True) for U in range(3) if inc[U] > m - 1e-9)
        if "--psi5dense" in sys.argv: OBJ = drop_dense
        if "--psi5densemean" in sys.argv: OBJ = drop_dense_mean
        if "--psi5mean" in sys.argv: OBJ = lambda H, t: psi4(H, t, True, mean=True)   # lambda = 1/3 each
        if "--psi5small" in sys.argv: OBJ = lambda H, t: drop(H, t, min)
        if "--psi5large" in sys.argv: OBJ = lambda H, t: drop(H, t, max)
        if "--psimean" in sys.argv: OBJ = lambda H, t: psi(H, t, "mean")
        best, H = search(t, [x, y, z], iters, seed)
        _, nT = phi(H, t)
        print(json.dumps(dict(t=t, s=[x, y, z], phi=round(best, 6), triangles=nT, H=H[3:])))
