"""Tests for the BES triangle instruments.  Expected values are worked out by hand, not captured.

Run: uv run --with pytest --with ortools --with numpy --with scipy pytest scripts/bes-triangles/tests
"""
import json, pathlib, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import graphs

def run(script, *args):
    out = subprocess.run([str(ROOT / script), *map(str, args)], capture_output=True, text=True, check=True)
    return json.loads(out.stdout.strip().splitlines()[-1])

def test_bes_f_n1_small_exact():
    # BES 1975: f(n,1) = min{4, n}
    assert run("exact.py", 3, 1, "--time", 30)["best"] == 3
    r = run("exact.py", 4, 1, "--time", 30)
    assert r["best"] == 4 and r["status"] == "OPTIMAL"

def test_fang_xu_construction_counts():
    # hand: tau = 2p*max(t^2, (p+t)(2t-p)); t=2,p=3 -> 6*max(4,5)=30 ; t=3,p=5 -> 10*max(9,8)=90
    for n, t, p, want in [(12, 2, 3, 30), (20, 3, 5, 90), (19, 3, 5, 90), (14, 2, 4, 32)]:
        mindeg, tri = graphs.stats(n, *graphs.fang_xu(n, t, p))
        assert mindeg >= n + t and tri == want, (n, t, p, mindeg, tri)

def test_checker_on_complete_tripartite():
    # K_{n,n,n}: min degree 2n, n^3 triangles
    n = 3; one = [[1] * n for _ in range(n)]
    assert graphs.stats(n, one, one, one) == (6, 27)

def test_reduced_t1_reaches_bes():
    # path-pattern reduction must reproduce f(n,1) = 4 for large n
    r = run("reduced.py", 1, 2, 3, 3, "--time", 30)
    assert r["best"] == 4 and r["status"] == "OPTIMAL"

def test_cluster_t1_and_t2():
    # f = 2g: g(1) = 2; Fang-Xu cluster at t=2, p=3: 3*max(4, 5*1) = 15
    assert run("cluster.py", 1, 1, 2, 1, "--time", 30)["best"] == 2
    r = run("cluster.py", 2, 3, 5, 2, "--time", 60)
    assert r["best"] == 15 and r["status"] == "OPTIMAL"

def fx_cluster(t, p):
    """Fang-Xu cluster: X (p) complete to Y (p+t) and Z (t); Y-Z each Y-vertex >= 2t-p, each Z-vertex >= t."""
    x, y, z = p, p + t, t
    e01 = [[1] * y for _ in range(x)]; e20 = [[1] * x for _ in range(z)]
    e12 = [[0] * z for _ in range(y)]
    need = max(2 * t - p, 0)
    for j in range(y):
        for r in range(max(need, 1) if j < y else 0):
            e12[j][(j + r) % z] = 1
    for k in range(z):                      # top up Z-vertices to t
        j = 0
        while sum(e12[jj][k] for jj in range(y)) < t:
            e12[j][k] = 1; j += 1
    return (x, y, z, e01, e12, e20)

def test_glue_explicit():
    # hand: glued graph has min degree >= n+t and exactly 2 tau(H) triangles
    for t, p, n in [(2, 3, 16), (2, 4, 18), (3, 5, 25), (1, 1, 7)]:  # n >= 2(y+z)+t, y=p+t, z=t
        H = fx_cluster(t, p)
        ok, tauH = graphs.cluster_stats(H, t)
        assert ok
        mindeg, tri = graphs.stats(n, *graphs.glue(n, t, H))
        assert mindeg >= n + t and tri == 2 * tauH, (t, p, n, mindeg, tri, tauH)
    # t=2, p=3: tau(H) = 3 * e(Y,Z); hand e(Y,Z) >= max(5*1, 2*2) = 5, so 2*15 = 30
    H = fx_cluster(2, 3); assert graphs.cluster_stats(H, 2)[1] == 15

def test_anti234_is_cluster_with_12():
    # hand: X(2)-Y(3) complete, Y-Z(4) complete, X_i sees the other half of Z: 2*3*2 = 12
    e01 = [[1] * 3 for _ in range(2)]; e12 = [[1] * 4 for _ in range(3)]
    e20 = [[1 if i == (1 if k < 2 else 0) else 0 for i in range(2)] for k in range(4)]
    assert graphs.cluster_stats((2, 3, 4, e01, e12, e20), 2) == (True, 12)

def test_continuous_k1_controls():
    # hand: k = 1 dir optimum is Fang-Xu at p = phi: value phi; anti family at y = 3/2: value 3/2
    phi = (1 + 5 ** 0.5) / 2
    assert abs(run("continuous.py", 1, "dir", "--starts", 50)["best"] - phi) < 1e-6
    assert abs(run("continuous.py", 1, "anti", "--starts", 50)["best"] - 1.5) < 1e-6

def test_lp_edge_lower_bounds():
    # the LP is a lower bound; on the Fang-Xu cell (3,5,2) at t=2 it is tight at 15 = 3*max(4,5),
    # on anti234 it is tight at 12, and on (8,10,8) it is weak: 8 < 10 <= Fang-Xu's 6*8/5
    assert run("lp_edge.py", 2, 3, 5, 2)["lp"] == 15
    assert run("lp_edge.py", 2, 2, 3, 4)["lp"] == 12
    assert run("lp_edge.py", 2, 8, 10, 8)["lp"] < 10

def test_w464_meets_S_in_t_cubed():
    # hand: S = first 2 of each part spans K_{2,2,2} (8 triangles); the block on the last
    # (2, 4, 2) vertices is complete and gives 16 more, none meeting S
    e01 = [[int(i < 2 or j >= 2) for j in range(6)] for i in range(4)]
    e12 = [[int(j < 2 or k >= 2) for k in range(4)] for j in range(6)]
    e20 = [[int(k < 2 or i >= 2) for i in range(4)] for k in range(4)]
    tri = [(i, j, k) for i in range(4) for j in range(6) for k in range(4) if e01[i][j] and e12[j][k] and e20[k][i]]
    assert len(tri) == 24 and sum(1 for i, j, k in tri if i < 2 or j < 2 or k < 2) == 8
    assert run("meetS.py", 2, 4, 6, 4, "--time", 30)["meetS"] == 8

def test_free_padding_rebuilds_c575():
    # hand: FX core t=2, p=3 rotated once is (V0,V1,V2) = (Y,Z,X) = (5,2,3), 15 triangles,
    # |V0| = 5 >= |V2| + t = 5; pad d1 = 5 (5 + 2 <= 2 + 5), d2 = 2 -> sizes (5,7,5), still 15
    E = graphs.rotate(fx_cluster(2, 3))
    assert E[:3] == (5, 2, 3) and graphs.cluster_stats(E, 2) == (True, 15)
    H = graphs.pad(E, 2, 5, 2)
    assert H[:3] == (5, 7, 5) and graphs.cluster_stats(H, 2) == (True, 15)
    # an oriented (|V1| >= |V0| + t) cluster: 5 + 2 <= 7
    assert H[0] + 2 <= H[1]

def test_phi_controls():
    # hand: anti234 has tau = 12, and the class-constant circulation (V0->V1: 1/3 each into V1_0,
    # V1->V2: weights making every triangle carry exactly 1) has |f| = 6, so 12 <= t|f| <= Phi <= 12
    r = run("phi.py", "check")
    assert abs(r["anti234"][0] - 12) < 1e-9 and r["anti234"][1] == 12
    assert r["fx_t2_p3"][0] <= 15 + 1e-9 and r["fx_t2_p3"][1] == 15   # Phi <= tau always

def test_arcsum_exact_anti234():
    # hand: anti234 is tight on every arc, so each L_i equals tau = 12
    r = run("arcsum_exact.py", 2, 2, 3, 4, "max", "--time", 30)
    assert r["best"] == 12 and r["status"] == "OPTIMAL"

def test_psi_witness_t5():
    # hand: sizes (10,5,8); V0 hubs (2) complete to V1, other 8 see 2 of V1 (circulant); V1-V2, V2-V0
    # complete.  Potentials -5 (hubs), 6 (other V0), 0 (V1), 1 (V2), t = 5:
    #   V1->V2: 40 arcs * (5+0-1) = 160;  V2->V0: 8*2 hub arcs * (5+1+5) = 176 (others 0);
    #   V0->V1: 10 hub arcs * 0 + 16 arcs * (5+6-0) = 176.   All < 1.5 * 125 = 187.5.
    e01 = [[1] * 5 if u < 2 else [int(j in ((2 * (u - 2)) % 5, (2 * (u - 2) + 1) % 5)) for j in range(5)] for u in range(10)]
    H = (10, 5, 8, e01, [[1] * 8 for _ in range(5)], [[1] * 10 for _ in range(8)])
    ok, tri = graphs.cluster_stats(H, 5)
    assert ok and tri == 208   # hand: hubs 2*5*8 = 80, others 8*2*8 = 128
    p = [[-5] * 2 + [6] * 8, [0] * 5, [1] * 8]
    sums = [sum(max(0, 5 + p[i][u] - p[(i + 1) % 3][v]) for u in range(H[i]) for v in range(H[(i + 1) % 3]) if H[3 + i][u][v]) for i in range(3)]
    assert sums == [176, 160, 176]

def test_psi5_controls():
    # hand upper bound: anti234 with p = m = (0, 0, 1 on V2): a V0 vertex has in = 2 arcs * (2+1-0) = 6
    # and out = 3 arcs * (2+0-0) = 6, so sum over V0 = 12; Psi5 <= Phi <= tau = 12 and the LP gives 12
    import importlib.util
    spec = importlib.util.spec_from_file_location("phi", ROOT / "phi.py")
    ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)
    assert abs(ph.psi4(ph.anti234(), 2, True) - 12) < 1e-6
    # psiW (t=5): the per-class relaxation is <= 176 by hand (test_psi_witness_t5), the per-vertex one clears 187.5
    e01 = [[1] * 5 if u < 2 else [int(j in ((2 * (u - 2)) % 5, (2 * (u - 2) + 1) % 5)) for j in range(5)] for u in range(10)]
    H = (10, 5, 8, e01, [[1] * 8 for _ in range(5)], [[1] * 10 for _ in range(8)])
    assert ph.psi(H, 5) <= 176 + 1e-6 and ph.psi4(H, 5, True) >= 187.5

def _load(name):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, ROOT / f"{name}.py")
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m

def test_split_half_on_anti234():
    # hand lower bound: class-constant flow 1/3, 1/6, 1/2 on V0->V1 (6 arcs), V1->V2 (12), V2->V0 (4)
    # carries 2 per class, |f| = 6.  Half split gives class caps (lam_i + lam_{i+1})/2; lam = (2/3, 0, 1/3)
    # yields exactly (1/3, 1/6, 1/2), so the bound is >= t|f| = 12; it is <= Psi5(anti234) = 12.
    sb = _load("split_bound")
    assert abs(sb.split(sb.ph.anti234(), 2, "half") - 12) < 1e-6

def test_drop_smallest_witness_t4():
    # dropW (Lean TwoClass.dropW): sizes (8,4,5), V0 i -> V1 j iff j >= 2 or j = i % 2; rest complete.
    # hand, t = 4, p0 = 2, p1 = (-4,-4,5,6), p2 = 0:
    #   V0 vertex: in = 5*(4+0-2) = 10, out = (4+2+4) + (4+2-5) + 0 = 11      -> 8 * 11 = 88
    #   V2 vertex: in = 0 + 0 + 9 + 10 = 19, out = 8*(4+0-2) = 16              -> 5 * 19 = 95
    # so dropping V1 (the smallest part) gives at most 95 < 96 = 1.5 * 4^3.
    ph = _load("phi")
    e01 = [[int(j >= 2 or j == i % 2) for j in range(4)] for i in range(8)]
    H = (8, 4, 5, e01, [[1] * 5 for _ in range(4)], [[1] * 8 for _ in range(5)])
    assert ph.is_cluster(H, 4)
    assert ph.psi4(H, 4, True, (0, 2)) <= 95 + 1e-6
    assert ph.psi4(H, 4, True) >= 96          # the full Psi5 conjecture survives (LP value 100.54)

def test_walk_bound_is_a_lower_bound():
    # every walk/split bound is a restricted Psi5 dual, so it never exceeds Psi5 (soundness), and the
    # walk bound reaches anti234's value 12 (survival-file observation, re-asserted here)
    wb = _load("walk_bound"); sb = _load("split_bound"); ph = wb.ph
    H = ph.anti234(); psi5 = ph.psi4(H, 2, True)
    assert abs(wb.walk(H, 2) - 12) < 1e-6
    for H in (ph.anti234(), ph.fx_t2_p3()):
        for r in ("harm", "half", "small"):
            assert sb.split(H, 2, r) <= ph.psi4(H, 2, True) + 1e-6
        assert wb.walk(H, 2) <= ph.psi4(H, 2, True) + 1e-6

def test_two_class_universal_K224():
    # K(2,2,4), t = 2, drop V1 (complete to both).  Lower bound by hand (universal routing): uniform g = 1/4
    # on the 8 arcs V2 -> V0, beta_x = g_in(x)/|V1| = 1/2, alpha_z = g_out(z)/|V1| = 1/4, alpha_x = 1/4,
    # beta_z = 0, lambda = (3/4, 0, 1/4); |g| = 2 per class, value 3 * t * 2 = 12.
    # Upper bound by hand: p = +1/2 on V0, -1/2 on V1, 0 on V2: a V0 vertex has in = 4 * 1.5 = 6 and
    # out = 2 * 3 = 6; a V2 vertex has in = 2 * 1.5 = 3 and out = 2 * 1.5 = 3; both class sums are 12.
    ph = _load("phi")
    H = (2, 2, 4, [[1] * 2 for _ in range(2)], [[1] * 4 for _ in range(2)], [[1] * 2 for _ in range(4)])
    assert abs(ph.psi4(H, 2, True, (0, 2)) - 12) < 1e-6

def test_uniform_dual_balancing_on_anti234():
    # anti234 (t = 2).  The matrix-balancing circulation is class-constant, in ratio 1/3 : 1/6 : 1/2 on
    # V0->V1 (6 arcs), V1->V2 (12), V2->V0 (4); it is of the form a_u/a_v with a constant per class.
    # Unit budgets by hand: V0, V1 split (1/2, 1/2); V2 all out (beta = 1).  Capacities are then
    # 1, 1/2, 3/2 = 3 * (1/3, 1/6, 1/2), so |f| = 3 * (2 + 2 + 2) = 18 and t|f| = 36 = (9/2) t^3.
    # Upper bound: at p = (0, 0, 1 on V2) every vertex has max(in, out) = 6, 4, 3: 2*6 + 3*4 + 4*3 = 36.
    sb = _load("shape_bound")
    assert abs(sb.bound(sb.ph.anti234(), 2, ["bal"]) - 36) < 1e-6
    assert abs(3 * sb.ph.psi4(sb.ph.anti234(), 2, True, mean=True) - 36) < 1e-6

def test_laplacian_dual_hand_values():
    # anti234: L theta = o - io with class-constant theta (theta2 = 0): 5th0 - 3th1 - 2th2 = 1,
    # 6th1 - 2th0 - 4th2 = 2  ->  theta = (1/2, 1/2, 0).  e = 22; energy = 12 arcs * (1/2)^2 (V1->V2)
    # + 4 * (1/2)^2 (V2->V0) = 4; |f| = 18 = (9/2) t^2.
    # K(2,2,4): 6th0 - 2th1 - 4th2 = -2, th0 + th1 = 0 (theta2 = 0)  ->  theta = (-1/4, 1/4, 0); e = 20,
    # energy = 4/4 + 8/16 + 8/16 = 2; |f| = 18.  Both have range 1/2 <= 1, so they are valid duals.
    lb = _load("laplace_bound")
    v, osc, th = lb.laplace(lb.ph.anti234())
    assert abs(v - 18) < 1e-9 and abs(osc - 0.5) < 1e-9
    assert abs(th[0] - th[5] - 0.5) < 1e-9 and abs(th[2] - th[5] - 0.5) < 1e-9
    K = (2, 2, 4, [[1] * 2 for _ in range(2)], [[1] * 4 for _ in range(2)], [[1] * 2 for _ in range(4)])
    v, osc, _ = lb.laplace(K)
    assert abs(v - 18) < 1e-9 and abs(osc - 0.5) < 1e-9

def _K(x, y, z):
    return (x, y, z, [[1] * y for _ in range(x)], [[1] * z for _ in range(y)], [[1] * x for _ in range(z)])

def test_triangle_circulation_and_mintri_on_K224():
    # K(2,2,4): tau = 16; arc codegrees 4 (V0->V1, 4 arcs), 2 (V1->V2, 8 arcs), 2 (V2->V0, 8 arcs),
    # sum tau(a)^2 = 64 + 32 + 32 = 128, so 9 tau^2 / 128 = 18 = (9/2) t^2.  Every triangle has
    # S = 4 + 2 + 2 = 8, and 2 tau / (t^2 S) = 32 / 32 = 1 (MinTriangleConjecture tight).
    lb = _load("laplace_bound")
    assert abs(lb.tri_value(_K(2, 2, 4)) - 18) < 1e-9
    assert abs(lb.mintri_ratio(_K(2, 2, 4), 2) - 1) < 1e-9

def test_triW_breaks_triangle_circulation_not_mintri():
    # triW (Lean ArcCodegree.triW), t = 6: V0 = X1 (6) + X2 (50), V1 = y0 + Y1 (5), |V2| = 11.
    # tau = 11 * (6*6 + 50*1) = 946.  sum tau(a)^2 = 11 * [11*86 + 36*5 + (56)^2 + 216 + 50] = 49808,
    # so 9 tau^2 / 49808 = 161.70... < 162 = (9/2) 36.  min S = 11 + 6 + 6 = 23 (X1 Y1 V2),
    # 2 tau / (36 * 23) = 1892 / 828 > 1.
    lb = _load("laplace_bound")
    e01 = [[1 if (i < 6 or j == 0) else 0 for j in range(6)] for i in range(56)]
    H = (56, 6, 11, e01, [[1] * 11 for _ in range(6)], [[1] * 56 for _ in range(11)])
    assert abs(lb.tri_value(H) - 9 * 946 ** 2 / 49808) < 1e-6 and lb.tri_value(H) < 162
    assert abs(lb.mintri_ratio(H, 6) - 1892 / 828) < 1e-9

def test_mintri_fails_on_balanced_Kttt():
    # K(2,2,2) at t = 2 (balanced sibling): tau = 8, every arc codegree 2, S = 6, ratio 16/24 = 2/3.
    lb = _load("laplace_bound")
    assert abs(lb.mintri_ratio(_K(2, 2, 2), 2) - 2 / 3) < 1e-9

def test_harmonic_triangle_hand_values():
    # HarmonicTriangle ratio = sum_T 1/S(T) / (t^2/2).
    # K(2,2,4): 16 triangles, S = 8 each: 2 / 2 = 1 (tight).  K(2,2,2): 8 triangles, S = 6: (4/3)/2 = 2/3.
    # triW (t = 6): 330 triangles X1 Y1 V2 with S = 11+6+6 = 23, 66 triangles X1 y0 V2 with
    # S = 11+56+6 = 73, 550 triangles X2 y0 V2 with S = 11+56+1 = 68; divide by 18.
    lb = _load("laplace_bound")
    assert abs(lb.harm_ratio(_K(2, 2, 4), 2) - 1) < 1e-9
    assert abs(lb.harm_ratio(_K(2, 2, 2), 2) - 2 / 3) < 1e-9
    e01 = [[1 if (i < 6 or j == 0) else 0 for j in range(6)] for i in range(56)]
    H = (56, 6, 11, e01, [[1] * 11 for _ in range(6)], [[1] * 56 for _ in range(11)])
    assert abs(lb.harm_ratio(H, 6) - (330 / 23 + 66 / 73 + 550 / 68) / 18) < 1e-9

def _sinkW(t, extra):
    # locW family (Lean ArcCodegree.locW at t = 2, liveW at t = 3 with extra = True):
    # V0 = x0 + X1, V1 = Y0 sinks + Y1 (|Y1| = t), |V2| = 2t, |V0| = 3t, |V1| = 3t + 1.
    n0, n1, n2 = 3 * t, 3 * t + 1, 2 * t; y1 = n1 - t
    e01 = [[1 if (i >= 1 or j < y1 or (extra and j == y1)) else 0 for j in range(n1)] for i in range(n0)]
    e12 = [[1 if j >= y1 else 0 for _ in range(n2)] for j in range(n1)]
    return (n0, n1, n2, e01, e12, [[1] * n0 for _ in range(n2)])

def test_sink_witnesses_kill_local_forms():
    # locW (t = 2, sizes 6,7,4): x0 points only into the sinks, so it is in no triangle (local ratio 0).
    # liveW (t = 3, sizes 9,10,6): x0 -> y* gives 6 triangles x0 y* z with S = 6 + 9 + 1 = 16:
    # h(x0) = 6/16 = 3/8; all 9 V0 vertices are live, so 9 * (3/8) / (9/2) = 3/4.
    lb = _load("laplace_bound")
    H = _sinkW(2, False)
    assert H[:3] == (6, 7, 4) and lb.ph.is_cluster(H, 2) and lb.local_ratio(H, 2) == 0
    H = _sinkW(3, True)
    assert lb.ph.is_cluster(H, 3)
    lb.LIVE = True
    try:
        assert abs(lb.local_ratio(H, 3) - 0.75) < 1e-9
    finally:
        lb.LIVE = False
    assert lb.harm_ratio(H, 3) > 1 and lb.mintri_ratio(H, 3) > 1

def test_private_gadget_kills_every_vertex_link():
    # gadW (Lean ArcCodegree.gadW), t = 3, sizes (6, 11, 10): x* -> Y* (7) -> Z* (7) -> x* private.
    # tau(x*) = 49, each triangle S = 7 + 1 + 7 = 15, L(x*) = 49: ratio 2*49*49/(9*49*15) = 98/135.
    # Core vertices satisfy the bound, so the exists-vertex form passes (> 1).
    lb = _load("laplace_bound")
    e01 = [[1 if (i >= 1 or j <= 6) else 0 for j in range(11)] for i in range(6)]
    e12 = [[1 if (j >= 7 or k <= 6) else 0 for k in range(10)] for j in range(11)]
    e20 = [[1 if ((k <= 6) == (i == 0)) else 0 for i in range(6)] for k in range(10)]
    H = (6, 11, 10, e01, e12, e20)
    assert lb.ph.is_cluster(H, 3)
    lb.PRE = True
    try:
        assert abs(lb.link_ratio(H, 3) - 98 / 135) < 1e-9
    finally:
        lb.PRE = False
    assert lb.link_ratio(H, 3) > 1


def test_min_s_rule_on_private_gadget():
    # LinkMinSRule (Lean ArcCodegree.LinkMinSRule) on gadW, t = 3.  Core X(5) -> Y(4) -> Z(3) -> X gives
    # 60 triangles with S = 3 + 5 + 4 = 12; the private x* triangles (49) have S = 15, so tau = 109 and the
    # min-S triangles are the core ones.  A core i in X: tau(i) = 12, sum S = 144, N+(i) = V1 carries all
    # 109 triangles, so L = 109 and the ratio is 2*109*12 / (9*144) = 109/54.
    lb = _load("laplace_bound")
    e01 = [[1 if (i >= 1 or j <= 6) else 0 for j in range(11)] for i in range(6)]
    e12 = [[1 if (j >= 7 or k <= 6) else 0 for k in range(10)] for j in range(11)]
    e20 = [[1 if ((k <= 6) == (i == 0)) else 0 for i in range(6)] for k in range(10)]
    H = (6, 11, 10, e01, e12, e20)
    assert abs(lb.mintri_ratio(H, 3) - 109 / 54) < 1e-9
    lb.MINS = True
    try:
        assert abs(lb.link_ratio(H, 3) - 109 / 54) < 1e-9
    finally:
        lb.MINS = False


def test_merge_graphon_known_answers_and_counterexample():
    # Known answer: K(1,1,2) as a k = 1 graphon has W = (1, 2, 2), harm = 1 / (1 + 1/2 + 1/2) = 1/2.
    mg = _load("merge_graphon")
    from fractions import Fraction as F
    w = [[F(1)], [F(1)], [F(2)]]; A = [[[F(1)]], [[F(1)]], [[F(1)]]]
    assert mg.is_cluster(w, A) and mg.harm(w, A) == F(1, 2)
    # Duplicating a class (blow-up) leaves harm unchanged, and merging it back recovers the k = 1 value.
    w2 = [[F(1, 2), F(1, 2)], [F(1)], [F(2)]]; A2 = [[[F(1)], [F(1)]], [[F(1)]], [[F(1), F(1)]]]
    assert mg.harm(w2, A2) == F(1, 2) and mg.harm(*mg.merge(w2, A2, 0)) == F(1, 2)
    # Recorded counterexample (Lean MergeMonotoneK2): a cluster where every part's merge raises harm.
    h = mg.harm(mg.W_CE, mg.A_CE)
    assert mg.is_cluster(mg.W_CE, mg.A_CE)
    for p in range(3):
        wm, Am = mg.merge(mg.W_CE, mg.A_CE, p)
        assert mg.is_cluster(wm, Am) and h < mg.harm(wm, Am) * F(4, 5)   # ratios 0.749, 0.758, 0.686


def test_sprinkle_witness_kills_live_arc_average():
    # sprW (Lean ArcCodegree.sprW), t = 8, sizes (16, 72, 17).  Hand counts: 1024 core triangles S = 33,
    # 128 through Y and z' S = 97, 1024 through B and z' S = 89; tau = 2176.  Live-arc average on V0:
    # E S = (128 * 361/9 + 1024 * 89) / 1152 = 6769/81, ratio 2 tau / (t^2 E S) = 4352 * 81 / 433216.
    lb = _load("laplace_bound")
    x, y, z = 16, 72, 17
    e01 = [[1] * y for _ in range(x)]
    e12 = [[1 if (j < 8 or k >= 8) else 0 for k in range(z)] for j in range(y)]
    e20 = [[1 if (k < 8 or k >= 16) else 0 for _ in range(x)] for k in range(z)]
    H = (x, y, z, e01, e12, e20)
    assert lb.ph.is_cluster(H, 8) and len(lb.ph.arcs_and_triangles(H)[2]) == 2176
    lb.AVG, lb.AVGMIN = "a", True
    try:
        assert abs(lb.avg_ratio(H, 8) - 4352 * 81 / 433216) < 1e-9
    finally:
        lb.AVG, lb.AVGMIN = None, False


def test_cover_budget_maxharm_known_answers():
    # Hand values.  K(2,2,4), t = 2: cover the 2x2 pair (tau* = 4 = t^2); codegrees (4, 2, 2), so
    # max = 4 and maxharm = 16 / 4 = 4; BudgetPacking = t^2/2 = 2 (tight).  anti234: cover the four
    # V2 -> V0 arcs (tau* = 4); codegrees (2, 1, 3), maxharm = 12 / 3 = 4; budget 2.  Balanced
    # K(2,2,2) has budget 4/3 < 2 (it must fail).
    tc = _load("tri_cover")
    K224, anti = _K(2, 2, 4), tc.ph.anti234()
    assert abs(tc.cover(K224) - 4) < 1e-9 and abs(tc.cover(anti) - 4) < 1e-9
    assert abs(tc.maxharm(K224) - 4) < 1e-12 and abs(tc.maxharm(anti) - 4) < 1e-12
    assert abs(tc.budget(K224) - 2) < 1e-9 and abs(tc.budget(anti) - 2) < 1e-9
    assert abs(tc.budget(_K(2, 2, 2)) - 4 / 3) < 1e-9


def test_share_witness():
    # shareW (Lean ArcCodegree.shareW), t = 3, (3, 4, 6): every triangle has codegrees (4, 2, 4), S/max = 5/2,
    # tau = 48, so MaxShare ratio 2 tau / sum S/max = 96 / 120 = 4/5.
    tc = _load("tri_cover")
    rows = ["101", "011", "101", "110", "110", "011"]
    H = (3, 4, 6, [[1] * 4 for _ in range(3)], [[1] * 6 for _ in range(4)], [[int(ch) for ch in r] for r in rows])
    assert tc.ph.is_cluster(H, 3)
    assert abs(tc.maxshare(H, 3)[0] - 4 / 5) < 1e-12


def test_part_cover_and_triple_witness():
    # Hand values.  PartCover bound min_j t_j t_{j+1} with t_j = min slack on V_j: K(2,2,4) has slacks
    # (4, 2, 2), bound min(8, 4, 8) = 4 = its cover number.  anti234 (t = 2): the best transversal meets
    # 2 + 1 = 3 = 2t - 1 cover arcs.  anti468 (Lean ArcCodegree.anti468), cover F = all 16 V2 -> V0 arcs:
    # a V0 vertex carries 4, a V2 vertex 2, V1 none, so the best transversal (a V2 vertex not adjacent to
    # the V0 vertex) meets 6 < 7 = 2t - 1.
    tl = _load("triple_lemma")
    K224 = _K(2, 2, 4)
    assert tl.solve(K224, False) == 4 and tl.solve(tl.ph.anti234()) == 3
    tl.PART = True
    try:
        assert tl.sigma_min(K224) == (4, True)
    finally:
        tl.PART = False
    nbr = [[0, 2], [0, 3], [2, 3], [0, 1], [1, 2], [0, 1], [1, 3], [2, 3]]
    e20 = [[int(i in r) for i in range(4)] for r in nbr]
    H = (4, 6, 8, [[1] * 6 for _ in range(4)], [[1] * 8 for _ in range(6)], e20)
    assert tl.ph.is_cluster(H, 4)
    inc = lambda i, k: 4 + 2 - e20[k][i]
    assert max(inc(i, k) for i in range(4) for k in range(8)) == 6


def test_vertex_count_route_witness():
    # anti458 (Lean ArcCodegree.anti458), t = 4: V0-V1, V1-V2 complete, each V2 vertex sees 3 V0 vertices.
    # Hand: min slacks (t0, t1, t2) = (4 + 5 - 5, 4 + 8 - 8, 5 + 3 - 4) = (4, 4, 4); tau(v) = 4*5 = 20 on V0
    # (each V0 vertex has 4 V2-neighbours), 24 = e(V0,V2) on V1, 3*5 = 15 on V2.  So VertexCount holds on
    # V0, V1 (>= 16) and fails on V2, and the best n_j t_{j-1} t_j is 5 * 16 = 80 = 1.25 t^3 while tau = 120.
    tl = _load("triple_lemma")
    nbr = [[0, 2, 3], [0, 1, 3], [1, 2, 3], [1, 2, 3], [1, 2, 3], [0, 1, 2], [1, 2, 3], [0, 1, 3]]
    H = (4, 5, 8, [[1] * 5 for _ in range(4)], [[1] * 8 for _ in range(5)],
         [[int(i in r) for i in range(4)] for r in nbr])
    assert tl.ph.is_cluster(H, 4) and len(tl.ph.arcs_and_triangles(H)[2]) == 120
    assert tl.vertex_count(H) == ([0, 1], [64, 80, 128])


def test_deletion_game_sound_on_explicit_graphs():
    # The game value is a lower bound on tau for every graph in its (sizes, slack) state, so it must not
    # exceed hand-counted explicit graphs.  K(2,2,2): slacks (2,2,2), tau = 8.  anti234: slacks (2,2,2),
    # tau = 12.  The (4,4,6) cluster X2,X3 -> Y complete, X0,X1 <- Z complete, X2,X3 <- Z4,Z5, Y -> Z
    # complete: slacks (2,2,2), tau = 2*4*2 = 16.  Clipping negative slack bounds at 0 once gave 18 there.
    # Controls: partCount makes K(t,t,t) exactly t^3 and K(t,t,2t) (slacks (2t,t,t)) exactly 2t^3.
    import importlib.util
    spec = importlib.util.spec_from_file_location("deletion_game", ROOT / "deletion_game.py")
    g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
    for mx in (False, True):
        g.MAX = mx; g.V.cache_clear(); g.VM.cache_clear()
        assert g.V((2, 2, 2), (2, 2, 2)) == 8 and g.V((2, 2, 4), (4, 2, 2)) == 16
        assert g.V((2, 3, 4), (2, 2, 2)) <= 12 and g.V((4, 4, 6), (2, 2, 2)) <= 16


def test_memory_game_sound_and_sharper():
    # The memory game (deletion_game.VMem) carries each part's min/max in-degree and only allows real
    # transitions: deleting from V_j freezes V_{j-1}'s extremes and moves V_{j+1}'s down by at most 1.
    # Sound: K(2,2,2) = 8, K(2,2,4) = 16 exactly, anti234 <= 12, the explicit (4,4,6) graph <= 16.
    # Teeth: at (4,6,8), t = 2 the memoryless game gives 8 and the memory game 16 (the CP-SAT optimum).
    import importlib.util
    spec = importlib.util.spec_from_file_location("deletion_game", ROOT / "deletion_game.py")
    g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
    assert g.VMemRoot((2, 2, 2), (2, 2, 2)) == 8 and g.VMemRoot((2, 2, 4), (4, 2, 2)) == 16
    assert g.VMemRoot((2, 3, 4), (2, 2, 2)) <= 12 and g.VMemRoot((4, 4, 6), (2, 2, 2)) <= 16
    g.MAX = True; g.V.cache_clear(); g.VM.cache_clear()
    assert g.V((4, 6, 8), (2, 2, 2)) == 8 and g.VMemRoot((4, 6, 8), (2, 2, 2)) == 16
