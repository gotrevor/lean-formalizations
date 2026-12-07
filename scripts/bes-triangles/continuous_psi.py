#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""k-class graphon search for the triangle-free relaxation Psi (t = 1):
   Psi = min_p max_i sum_{class-i class pairs (a,b)} w_a w_b A_ab (1 + p_a - p_b)_+
with class-constant potentials p.  Minimise Psi jointly over (w, A, p) subject to the cluster
condition and an orientation (dir: |V1| >= |V0| + 1, anti: |V0| >= |V1| + 1).  Class-constant p only
upper-bounds the true Psi of the blow-up, so a value >= 3/2 here is evidence, not proof; a value
< 3/2 is a candidate counterexample to PhiAnyAsymptotic's relaxation, to be checked on a blow-up.
With --vertex: Psi5 = min_p max_i sum_{classes a of V_i} w_a max(in_a, out_a) (per-vertex max of
in- and out-requirement sums) instead of Psi's per-class arc sums.
With --two: the two-class relaxation max_U min_p max_{i != U} (Psi5 class sums), i.e. the Psi5 dual
with lambda_U = 0 for the best single class U; one potential per choice of U.
Usage: continuous_psi.py K {dir,anti} [--starts N] [--seed S] [--show] [--vertex] [--two]"""
import argparse, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import minimize
spec = importlib.util.spec_from_file_location("cont", pathlib.Path(__file__).with_name("continuous.py"))
co = importlib.util.module_from_spec(spec); spec.loader.exec_module(co)

def split(v, k):
    n1 = 3 * k + 3 * k * k
    return v[:n1], v[n1:n1 + 3 * k].reshape(3, k), v[n1 + 3 * k:n1 + 3 * k + 3 * k * k].reshape(3, k, k), v[-1]

def run(k, mode, starts, seed, vertex=False, mean3=False):
    rng = np.random.default_rng(seed)
    nvar = 3 * k + 3 * k * k + 3 * k + 3 * k * k + 1
    bounds = [(0, 6)] * (3 * k) + [(0, 1)] * (3 * k * k) + [(-6, 6)] * (3 * k) + [(0, 12)] * (3 * k * k) + [(0, 50)]
    def cons(v):
        g, p, z, M = split(v, k)
        w, A = co.unpack(g, k)
        out = [co.cons(g, k, mode)]
        zc = []
        for i in range(3):
            j = (i + 1) % 3
            for a in range(k):
                for b in range(k):
                    zc.append(z[i, a, b] - (1 + p[i, a] - p[j, b]))
        out.append(np.array(zc))
        Ls = []
        if not vertex:
            for i in range(3):
                j = (i + 1) % 3
                Wi = w[i][:, None] * w[j][None, :]
                Ls.append(M - float((Wi * A[i] * z[i]).sum()))
        else:
            for i in range(3):
                h, j = (i - 1) % 3, (i + 1) % 3
                inn = (w[h][:, None] * A[h] * z[h]).sum(axis=0)      # per class of V_i
                outr = (w[j][None, :] * A[i] * z[i]).sum(axis=1)
                Ls.append(M - float((w[i] * np.maximum(inn, outr)).sum()))
            if mean3: Ls = [sum(Ls) / 3]      # lambda = 1/3 on every class
        out.append(np.array(Ls))
        return np.concatenate(out)
    best = None
    for _ in range(starts):
        x0 = np.concatenate([rng.uniform(0.2, 3.5, 3 * k), rng.uniform(0, 1, 3 * k * k), rng.uniform(-1, 1, 3 * k),
                             rng.uniform(0, 2, 3 * k * k), [10]])
        r = minimize(lambda v: v[-1], x0, method="SLSQP", bounds=bounds,
                     constraints=[dict(type="ineq", fun=cons)], options=dict(maxiter=800, ftol=1e-10))
        if not r.success or cons(r.x).min() < -1e-7: continue
        if best is None or r.fun < best.fun: best = r
    return best

def run_two(k, mode, starts, seed, drop=None, dense=False, mean=False):
    rng = np.random.default_rng(seed)
    ng = 3 * k + 3 * k * k; npz = 3 * k + 3 * k * k
    bounds = [(0, 6)] * (3 * k) + [(0, 1)] * (3 * k * k) + ([(-6, 6)] * (3 * k) + [(0, 12)] * (3 * k * k)) * 3 + [(0, 50)]
    def cons(v):
        g = v[:ng]; M = v[-1]; w, A = co.unpack(g, k)
        out = [co.cons(g, k, mode)]
        if drop is not None and not dense:    # class `drop` is the smallest part, and the only U tried
            tot = [w[i].sum() for i in range(3)]
            out.append(np.array([tot[i] - tot[drop] for i in range(3) if i != drop]))
        if drop is not None and dense:        # class `drop` has the largest incident arc density
            W = [w[i].sum() for i in range(3)]
            d = [float((w[i][:, None] * w[(i + 1) % 3][None, :] * A[i]).sum()) / (W[i] * W[(i + 1) % 3]) for i in range(3)]
            inc = [d[(i - 1) % 3] + d[i] for i in range(3)]
            out.append(np.array([inc[drop] - inc[i] for i in range(3) if i != drop]))
        for U in (range(3) if drop is None else [drop]):
            blk = v[ng + U * npz: ng + (U + 1) * npz]
            p = blk[:3 * k].reshape(3, k); z = blk[3 * k:].reshape(3, k, k)
            zc = [z[i, a, b] - (1 + p[i, a] - p[(i + 1) % 3, b]) for i in range(3) for a in range(k) for b in range(k)]
            out.append(np.array(zc))
            Ls = []
            for i in range(3):
                if i == U: continue
                h, j = (i - 1) % 3, (i + 1) % 3
                inn = (w[h][:, None] * A[h] * z[h]).sum(axis=0)
                outr = (w[j][None, :] * A[i] * z[i]).sum(axis=1)
                Ls.append(M - float((w[i] * np.maximum(inn, outr)).sum()))
            if mean: Ls = [sum(Ls) / 2]       # M - (S_A + S_C)/2 >= 0: equal lambda on the kept classes
            out.append(np.array(Ls))
        return np.concatenate(out)
    best = None
    for _ in range(starts):
        x0 = np.concatenate([rng.uniform(0.2, 3.5, 3 * k), rng.uniform(0, 1, 3 * k * k)] +
                            [np.concatenate([rng.uniform(-1, 1, 3 * k), rng.uniform(0, 2, 3 * k * k)]) for _ in range(3)] + [[10]])
        r = minimize(lambda v: v[-1], x0, method="SLSQP", bounds=bounds,
                     constraints=[dict(type="ineq", fun=cons)], options=dict(maxiter=800, ftol=1e-10))
        if not r.success or cons(r.x).min() < -1e-7: continue
        if best is None or r.fun < best.fun: best = r
    return best

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("k", type=int); ap.add_argument("mode", choices=["dir", "anti"])
    ap.add_argument("--starts", type=int, default=100); ap.add_argument("--seed", type=int, default=0); ap.add_argument("--show", action="store_true")
    ap.add_argument("--vertex", action="store_true"); ap.add_argument("--two", action="store_true")
    ap.add_argument("--drop", type=int, default=None, help="with --two: U fixed to this class, forced smallest")
    ap.add_argument("--dense", action="store_true", help="with --drop: force U densest (incident arc density) instead")
    ap.add_argument("--mean", action="store_true", help="with --two: equal lambda (average, not max) on the kept classes")
    a = ap.parse_args()
    b = run_two(a.k, a.mode, a.starts, a.seed, a.drop, a.dense, a.mean) if a.two else run(a.k, a.mode, a.starts, a.seed, a.vertex, a.mean)
    out = dict(k=a.k, mode=a.mode, drop=a.drop, dense=a.dense, mean=a.mean, starts=a.starts, seed=a.seed, psi=None if b is None else b.fun)
    if b is not None and a.show:
        g = b.x[:3 * a.k + 3 * a.k * a.k]; p = b.x[len(g):len(g) + 3 * a.k].reshape(3, a.k); w, A = co.unpack(g, a.k)
        out.update(w=np.round(w, 3).tolist(), A=np.round(A, 3).tolist(), p=np.round(p, 3).tolist())
    print(json.dumps(out))
