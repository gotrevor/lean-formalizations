#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""k-class graphon search for SpectralConjecture (t = 1): minimise e - d^T L^+ d over graphons.

For a quasi-random blow-up the Laplacian potential is class-constant to leading order, so the
functional is computed on the class quotient: nodes = the 3k classes, arc weight W = w_a w_b A_ab
between consecutive parts, d = out-weight minus in-weight, L the W-weighted Laplacian, taken per
strong component of the class digraph (W > 1e-9).  Target 9/2.  K(1,1,2) gives exactly 9/2.
Usage: continuous_spec.py K {dir,anti} [--starts N] [--seed S] [--show] [--tri]
  --local: minimise the LocalHarmonic ratio (part before the heaviest, worst class; target 1).
  --link --maxl: the class of the part before the heaviest that maximises L (worst near-tie).
  --link --mins: only classes of a min-S triangle (best choice).
  --vavg | --aavg [--avgmin]: averaged MinTriangle (live vertex or arc of the best or lightest part, then a triangle).
  --maxharm: the packing sum_T 1/max_{a in T} tau(a) (target >= 1, i.e. t^2).
  --pairarc: the arc-local bound max_i sum_{a in pair i} min(1, tau/in(head), tau/out(tail)) (target >= 1).
  --link [--pre]: minimise the LinkLocal2 ratio (--pre: worst live class of the part before the heaviest).
  --link: minimise the LinkLocal2 ratio (best vertex class, 2-local lower bound on tau; target 1).
  --harm: minimise the HarmonicTriangle ratio sum_T 1/S(T) / (1/2) (target 1).
  --tri: minimise the triangle-circulation value 9 tau^2 / sum_a tau(a)^2 instead (also target 9/2).
"""
import argparse, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import minimize
spec = importlib.util.spec_from_file_location("cont", pathlib.Path(__file__).with_name("continuous.py"))
co = importlib.util.module_from_spec(spec); spec.loader.exec_module(co)

def functional(v, k, ret=False):
    w, A = co.unpack(v, k); N = 3 * k
    W = np.zeros((N, N))
    for i in range(3):
        j = (i + 1) % 3
        W[i * k:(i + 1) * k, j * k:(j + 1) * k] = w[i][:, None] * w[j][None, :] * A[i]
    adj = W > 1e-9
    R = np.eye(N, dtype=bool) | adj
    for _ in range(N): R = R | ((R.astype(int) @ R.astype(int)) > 0)
    comp = [-1] * N; c = 0
    for x in range(N):
        if comp[x] < 0:
            for y in range(N):
                if R[x, y] and R[y, x]: comp[y] = c
            c += 1
    total = 0.0; osc = 0.0
    for cc in set(comp):
        vs = [x for x in range(N) if comp[x] == cc]
        S = W[np.ix_(vs, vs)]
        if S.sum() <= 1e-12: continue
        L = np.diag(S.sum(axis=1) + S.sum(axis=0)) - S - S.T
        d = S.sum(axis=1) - S.sum(axis=0)
        th = np.linalg.pinv(L) @ d
        total += S.sum() - float(th @ L @ th)
        osc = max(osc, float(th.max() - th.min()))
    return (total, osc) if ret else total

def tri_functional(v, k):
    """Triangle-circulation value 9 tau^2 / sum_a tau(a)^2 on the quasi-random blow-up (t = 1)."""
    w, A = co.unpack(v, k)
    tau = 0.0; sq = 0.0
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cod = (A[j] * w[l][None, :]) @ A[l]          # cod[y, x] = sum_z w_z A_j[y, z] A_l[z, x]
        arcs = w[i][:, None] * w[j][None, :] * A[i]
        sq += float((arcs * cod.T ** 2).sum()); tau += float((arcs * cod.T).sum())
    tau /= 3
    return 9 * tau * tau / sq if sq > 1e-12 else 0.0

def harm_functional(v, k):
    """HarmonicTriangle at t = 1: sum over class triples of (triangle mass) / S, divided by 1/2."""
    w, A = co.unpack(v, k)
    cods = []
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cods.append(((A[j] * w[l][None, :]) @ A[l]).T)  # cods[i][x, y]: codegree of an arc x -> y, parts i -> i+1
    # triangle class (x, y, z): mass w_x w_y w_z A0[x,y] A1[y,z] A2[z,x]; S = cod0[x,y] + cod1[y,z] + cod2[z,x]
    mass = w[0][:, None, None] * w[1][None, :, None] * w[2][None, None, :] * A[0][:, :, None] * A[1][None, :, :] * A[2].T[:, None, :]
    S = cods[0][:, :, None] + cods[1][None, :, :] + cods[2].T[:, None, :]
    return float((mass / np.maximum(S, 1e-12)).sum() / 0.5)

def maxharm_functional(v, k):
    """MaxHarmonic at t = 1: sum over class triples of (triangle mass) / max arc codegree; target >= 1."""
    w, A = co.unpack(v, k)
    cods = []
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cods.append(((A[j] * w[l][None, :]) @ A[l]).T)
    mass = w[0][:, None, None] * w[1][None, :, None] * w[2][None, None, :] * A[0][:, :, None] * A[1][None, :, :] * A[2].T[:, None, :]
    M = np.maximum(np.maximum(cods[0][:, :, None], cods[1][None, :, :]), cods[2].T[:, None, :])
    return float((mass / np.maximum(M, 1e-12)).sum())

def pairarc_functional(v, k):
    """PairArcBound at t = 1: max over pairs i of sum over arc classes (x, y) of arc mass times
    min(1, cod/in(y), cod/out(x)); target >= 1."""
    w, A = co.unpack(v, k)
    best = 0.0
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cod = ((A[j] * w[l][None, :]) @ A[l]).T                 # cod[x, y], arc part i -> part j
        ind = w[i] @ A[i]                                       # in-degree of class y of part j from part i
        outd = A[i] @ w[j]                                      # out-degree of class x of part i to part j
        term = np.minimum(1.0, np.minimum(cod / np.maximum(ind[None, :], 1e-12), cod / np.maximum(outd[:, None], 1e-12)))
        best = max(best, float((w[i][:, None] * w[j][None, :] * A[i] * term).sum()))
    return best

def local_functional(v, k, eps=1e-6):
    """LocalHarmonic at t = 1: part i before the heaviest part; min over classes x of part i
    (weight > eps) of W_i h_x / (1/2), h_x = sum over triangle classes through x of (mass / w_x) / S."""
    w, A = co.unpack(v, k)
    cods = []
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cods.append(((A[j] * w[l][None, :]) @ A[l]).T)
    mass = w[0][:, None, None] * w[1][None, :, None] * w[2][None, None, :] * A[0][:, :, None] * A[1][None, :, :] * A[2].T[:, None, :]
    S = cods[0][:, :, None] + cods[1][None, :, :] + cods[2].T[:, None, :]
    q = mass / np.maximum(S, 1e-12)
    W = w.sum(axis=1); i = (int(np.argmax(W)) - 1) % 3
    hx = q.sum(axis=tuple(a for a in range(3) if a != i)) / np.maximum(w[i], 1e-12)
    live = w[i] > eps
    if LIVE:
        live = live & (hx > 1e-9)
        return float((w[i][live].sum() * hx[live]).min() / 0.5) if live.any() else 9.0
    return float((W[i] * hx[live]).min() / 0.5) if live.any() else 9.0

LIVE = False

def link_functional(v, k, eps=1e-6, glob=False):
    """LinkLocal2 at t = 1: max over live vertex classes x of 2 L(x) tau(x) / sum_{T ∋ x} S(T)."""
    w, A = co.unpack(v, k)
    cods = []
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cods.append(((A[j] * w[l][None, :]) @ A[l]).T)          # cods[i][x, y], arc part i -> i+1
    mass = w[0][:, None, None] * w[1][None, :, None] * w[2][None, None, :] * A[0][:, :, None] * A[1][None, :, :] * A[2].T[:, None, :]
    S = cods[0][:, :, None] + cods[1][None, :, :] + cods[2].T[:, None, :]
    tot = mass.sum()
    if MINS:     # classes of a min-S triangle (triples of positive density)
        pos = (A[0][:, :, None] * A[1][None, :, :] * A[2].T[:, None, :] > 1e-6) & (w[0][:, None, None] > eps) & (w[1][None, :, None] > eps) & (w[2][None, None, :] > eps)
        if not pos.any(): return 0.0
        arg = pos & (S <= S[pos].min() + 1e-9)
        keepc = [arg.any(axis=tuple(b for b in range(3) if b != i)) for i in range(3)]
    best = 0.0
    tv = [mass.sum(axis=tuple(b for b in range(3) if b != i)) / np.maximum(w[i], 1e-12) for i in range(3)]
    for i in range(3):
        ax = tuple(b for b in range(3) if b != i)
        tri = tv[i]
        sumS = (mass * S).sum(axis=ax) / np.maximum(w[i], 1e-12)
        j, l = (i + 1) % 3, (i + 2) % 3
        # R(x): sum over triangle mass at x of the codegree of the opposite arc (part j -> part l)
        opp = [cods[1][None, :, :], cods[2].T[:, None, :], cods[0][:, :, None]][i]
        R = (mass * opp).sum(axis=ax) / np.maximum(w[i], 1e-12)
        Lp = (A[i] * w[j][None, :]) @ tv[j]                     # out-neighbours of x lie in part j
        Lm = (A[l].T * w[l][None, :]) @ tv[l]                   # in-neighbours of x lie in part l
        L = np.full_like(R, tot) if glob else np.maximum(R, np.maximum(Lp, Lm))
        live = (w[i] > eps) & (tri > 1e-9)
        if MINS: live = live & keepc[i]
        if MAXL:     # the class of the part before the heaviest that maximises L (worst among near-ties)
            if i != (int(np.argmax(w.sum(axis=1))) - 1) % 3: continue
            ok = w[i] > eps
            if not ok.any(): return 9.0
            top = L[ok].max(); sel = ok & (L >= top - 1e-9)
            vals = np.where(tri[sel] > 1e-12, 2 * L[sel] * tri[sel] / np.maximum(sumS[sel], 1e-12), 0.0)
            return float(vals.min())
        if PRE:      # every live class of the part before the heaviest part
            if i != (int(np.argmax(w.sum(axis=1))) - 1) % 3: continue
            return float((2 * L[live] * tri[live] / sumS[live]).min()) if live.any() else 9.0
        if live.any():
            best = max(best, float((2 * L[live] * tri[live] / sumS[live]).max()))
    return best

def avg_functional(v, k, eps=1e-9):
    """Averaged MinTriangle at t = 1: 2 tau / E_mu S, mu = a live vertex (AVG = "v") or live arc (AVG = "a") of
    part i, chosen by mass, then a uniform triangle through it.  Best part, or the lightest part if AVGMIN."""
    w, A = co.unpack(v, k)
    cods = []
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cods.append(((A[j] * w[l][None, :]) @ A[l]).T)
    mass = w[0][:, None, None] * w[1][None, :, None] * w[2][None, None, :] * A[0][:, :, None] * A[1][None, :, :] * A[2].T[:, None, :]
    S = cods[0][:, :, None] + cods[1][None, :, :] + cods[2].T[:, None, :]
    tot = mass.sum()
    if tot <= 1e-12: return 0.0
    n = w.sum(axis=1); best = 0.0
    for i in range(3):
        if AVGMIN and n[i] > n.min() + 1e-9: continue
        ax = (i, (i + 1) % 3, (i + 2) % 3); mi = np.transpose(mass, ax); Si = np.transpose(S, ax)   # axes: parts i, i+1, i+2
        if AVG == "v":
            tri = mi.sum(axis=(1, 2)); live = tri > eps
            if not live.any(): continue
            ms = (mi * Si).sum(axis=(1, 2))[live] / tri[live]; wt = w[i][live]
        else:
            tri = mi.sum(axis=2); live = tri > eps
            if not live.any(): continue
            arcm = (w[i][:, None] * w[(i + 1) % 3][None, :] * A[i])[live]
            ms = (mi * Si).sum(axis=2)[live] / tri[live]; wt = arcm
        best = max(best, float(2 * tot / ((wt * ms).sum() / wt.sum())))
    return best

PRE = False
MAXL = False
AVG = None
AVGMIN = False
MINS = False

def run(k, mode, starts, seed):
    rng = np.random.default_rng(seed)
    bounds = [(0, 6.0)] * (3 * k) + [(0, 1)] * (3 * k * k); best = None
    for _ in range(starts):
        x0 = np.concatenate([rng.uniform(0.2, 3.5, 3 * k), rng.uniform(0, 1, 3 * k * k)])
        r = minimize(OBJ, x0, args=(k,), method="SLSQP", bounds=bounds,
                     constraints=[dict(type="ineq", fun=co.cons, args=(k, mode))], options=dict(maxiter=500, ftol=1e-10))
        if co.cons(r.x, k, mode).min() < -1e-7: continue
        if best is None or r.fun < best.fun: best = r
    return best

OBJ = functional

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("--tri", action="store_true"); ap.add_argument("--harm", action="store_true"); ap.add_argument("--local", action="store_true"); ap.add_argument("--live", action="store_true"); ap.add_argument("--link", action="store_true"); ap.add_argument("--pre", action="store_true"); ap.add_argument("--maxl", action="store_true"); ap.add_argument("--mins", action="store_true"); ap.add_argument("--vavg", action="store_true"); ap.add_argument("--aavg", action="store_true"); ap.add_argument("--avgmin", action="store_true"); ap.add_argument("--maxharm", action="store_true"); ap.add_argument("--pairarc", action="store_true"); ap.add_argument("k", type=int); ap.add_argument("mode", choices=["dir", "anti"])
    ap.add_argument("--starts", type=int, default=60); ap.add_argument("--seed", type=int, default=0); ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    if a.tri: OBJ = tri_functional
    if a.harm: OBJ = harm_functional
    if a.local: OBJ = local_functional
    if a.live: LIVE = True
    if a.link: OBJ = link_functional
    if a.pre: PRE = True
    if a.maxl: MAXL = True
    if a.mins: MINS = True
    if a.vavg or a.aavg: AVG = "v" if a.vavg else "a"; OBJ = avg_functional
    if a.avgmin: AVGMIN = True
    if a.maxharm: OBJ = maxharm_functional
    if a.pairarc: OBJ = pairarc_functional
    b = run(a.k, a.mode, a.starts, a.seed)
    out = dict(k=a.k, mode=a.mode, tri=a.tri, harm=a.harm, local=a.local, starts=a.starts, seed=a.seed, spec=None if b is None else b.fun)
    if b is not None:
        out["osc"] = functional(b.x, a.k, True)[1]
        if a.show:
            w, A = co.unpack(b.x, a.k); out.update(w=np.round(w, 3).tolist(), A=np.round(A, 3).tolist())
    print(json.dumps(out))
