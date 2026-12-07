"""Independent checker: build explicit tripartite graphs and count triangles / min degree directly.

A graph is (n, AB, AC, BC) with AB[i][j] = 1 iff a_i ~ b_j, etc.  No solver involved.
"""
import itertools

def stats(n, AB, AC, BC):
    """Return (min degree, triangle count) by direct counting."""
    degA = [sum(AB[i]) + sum(AC[i]) for i in range(n)]
    degB = [sum(AB[i][j] for i in range(n)) + sum(BC[j]) for j in range(n)]
    degC = [sum(AC[i][k] for i in range(n)) + sum(BC[j][k] for j in range(n)) for k in range(n)]
    tri = 0
    for i in range(n):
        Bs = [j for j in range(n) if AB[i][j]]
        Cs = [k for k in range(n) if AC[i][k]]
        tri += sum(BC[j][k] for j in Bs for k in Cs)
    return min(degA + degB + degC), tri

def fang_xu(n, t, p):
    """Fang-Xu (arXiv:2609.20590, Sec. 2) construction, transcribed from the paper."""
    assert t <= p <= 2 * t and n >= 2 * p + 3 * t
    # H between X (p+t) and Y (t): step 1 cyclic t^2 edges, step 2 top up X-degrees to 2t-p
    H = [[0] * t for _ in range(p + t)]
    for j in range(t):
        for r in range(t):
            H[(j * t + r) % (p + t)][j] = 1
    for i in range(p + t):
        for j in range(t):
            if sum(H[i]) >= 2 * t - p:
                break
            H[i][j] = 1
    # index layout
    A1 = range(0, p); A2 = range(p, n - p); A3 = range(n - p, n)
    B1 = range(0, p + t); B2 = range(p + t, p + 2 * t); B3 = range(p + 2 * t, n)
    C1, C2, C3 = B1, B2, B3
    AB = [[0] * n for _ in range(n)]; AC = [[0] * n for _ in range(n)]; BC = [[0] * n for _ in range(n)]
    def join(M, U, W):
        for u in U:
            for w in W:
                M[u][w] = 1
    join(AB, A1, range(n)); join(AC, A1, C2)
    join(AB, A2, list(B2) + list(B3)); join(AC, A2, list(C2) + list(C3))
    join(AC, A3, range(n)); join(AB, A3, B2)
    join(BC, B1, list(C1) + list(C3)); join(BC, B3, C1)
    for a, i in enumerate(B1):           # H between B1 (X) and C2 (Y)
        for b, k in enumerate(C2):
            if H[a][b]: BC[i][k] = 1
    for a, k in enumerate(C1):           # H between C1 (X) and B2 (Y)
        for b, j in enumerate(B2):
            if H[a][b]: BC[j][k] = 1
    return AB, AC, BC

def glue(n, t, H):
    """Explicit gluing of two copies of an oriented cluster H = (x, y, z, e01, e12, e20) with y >= x + t
    into a balanced graph on parts of size n (see Lean `BesTriangles.glue`).
    e01[i][j]: V0_i ~ V1_j ; e12[j][k]: V1_j ~ V2_k ; e20[k][i]: V2_k ~ V0_i."""
    x, y, z, e01, e12, e20 = H
    assert y >= x + t and n >= 2 * (y + z) + t, 'big classes need n >= 2(y+z)+t'
    # part A = A* (n-2x) | A_b (x) | A_c (x);  B = B* (n-y-z) | B_c (y) | B_a (z);  C = C* (n-y-z) | C_a (z) | C_b (y)
    As, Ab, Ac = range(0, n - 2 * x), range(n - 2 * x, n - x), range(n - x, n)
    Bs, Bc, Ba = range(0, n - y - z), range(n - y - z, n - z), range(n - z, n)
    Cs, Ca, Cb = range(0, n - y - z), range(n - y - z, n - y), range(n - y, n)
    AB = [[0] * n for _ in range(n)]; AC = [[0] * n for _ in range(n)]; BC = [[0] * n for _ in range(n)]
    def join(M, U, W, flip=False):
        for u in U:
            for w in W:
                if flip: M[w][u] = 1
                else: M[u][w] = 1
    join(AB, As, Bs); join(AC, As, Cs)                      # big path
    join(AB, Ab, Bs); join(AC, Ac, Cs); join(BC, Bc, Cs)    # small-to-big
    join(AB, As, Ba); join(AC, As, Ca); join(BC, Bs, Cb)
    join(AB, Ab, Ba); join(BC, Bc, Cb); join(AC, Ac, Ca)    # free cross pairs, complete
    for i in range(x):                                       # copy 1 on (A_b, B_c, C_a)
        for j in range(y):
            if e01[i][j]: AB[Ab[i]][Bc[j]] = 1
    for j in range(y):
        for k in range(z):
            if e12[j][k]: BC[Bc[j]][Ca[k]] = 1
    for k in range(z):
        for i in range(x):
            if e20[k][i]: AC[Ab[i]][Ca[k]] = 1
    for i in range(x):                                       # copy 2 on (A_c, C_b, B_a)
        for j in range(y):
            if e01[i][j]: AC[Ac[i]][Cb[j]] = 1
    for j in range(y):
        for k in range(z):
            if e12[j][k]: BC[Ba[k]][Cb[j]] = 1
    for k in range(z):
        for i in range(x):
            if e20[k][i]: AB[Ac[i]][Ba[k]] = 1
    return AB, AC, BC

def cluster_stats(H, t):
    """(is_cluster, triangles) for H = (x, y, z, e01, e12, e20), counted directly."""
    x, y, z, e01, e12, e20 = H
    ok = all(sum(e01[i]) + sum(e20[k][i] for k in range(z)) >= y + t for i in range(x)) and \
         all(sum(e01[i][j] for i in range(x)) + sum(e12[j]) >= z + t for j in range(y)) and \
         all(sum(e12[j][k] for j in range(y)) + sum(e20[k]) >= x + t for k in range(z))
    tri = sum(e01[i][j] * e12[j][k] * e20[k][i] for i in range(x) for j in range(y) for k in range(z))
    return ok, tri

def rotate(H):
    """(V0,V1,V2) -> (V1,V2,V0): the same cyclic cluster with parts relabelled."""
    x, y, z, e01, e12, e20 = H
    return (y, z, x, e12, e20, e01)

def pad(H, t, d1, d2):
    """Free padding (Lean `free_padding`): needs |V0| >= |V2| + t and |V1| + d1 >= |V0| + t.
    Adds D1 (d1) to V1, D2 (d2) to V2; V0 -> D1, D1 -> D2, E1 -> D2 complete, nothing else."""
    a, b, c, e01, e12, e20 = H
    assert c + t <= a and a + t <= b + d1
    n01 = [row + [1] * d1 for row in e01]
    n12 = [row + [1] * d2 for row in e12] + [[0] * c + [1] * d2 for _ in range(d1)]
    n20 = [row[:] for row in e20] + [[0] * a for _ in range(d2)]
    return (a, b + d1, c + d2, n01, n12, n20)
