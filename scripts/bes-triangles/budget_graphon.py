#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""BudgetPacking on k-class graphons (t = 1), searched through its LP dual.

BudgetPacking: max sum_T y_T with arc loads <= 1 and sum_T y_T S(T) <= tau; target >= 1/2.  In a
quasi-random blow-up y symmetrises to class triples, and the dual is
    min  sum_{arc classes} (arc mass) u_a + lambda tau
    s.t. u_a + u_b + u_c + lambda S >= 1  on every class triple of positive mass,  u, lambda >= 0.
We minimise the dual jointly with the graphon (cluster constraints from continuous.py); the triple
constraints are multiplied by the triple mass so that massless triples impose nothing.  A feasible
point with value < 1/2 refutes BudgetPacking (hence HarmonicTriangle) at large t.
Usage: budget_graphon.py K {dir,anti} [--starts N] [--seed S] [--show] [--cover]
"""
import argparse, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import minimize
spec = importlib.util.spec_from_file_location("cont", pathlib.Path(__file__).with_name("continuous.py"))
co = importlib.util.module_from_spec(spec); spec.loader.exec_module(co)

def parts(v, k):
    n = 3 * k + 3 * k * k
    w, A = co.unpack(v[:n], k)
    u = v[n:n + 3 * k * k].reshape(3, k, k); lam = v[-1]
    return w, A, u, lam

def pieces(w, A):
    cods = []
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        cods.append(((A[j] * w[l][None, :]) @ A[l]).T)          # cods[i][x, y]: arc class x -> y, parts i -> i+1
    mass = np.einsum("x,y,z,xy,yz,zx->xyz", w[0], w[1], w[2], A[0], A[1], A[2])
    S = cods[0][:, :, None] + cods[1][None, :, :] + cods[2].T[:, None, :]
    return mass, S

def dual(v, k):
    w, A, u, lam = parts(v, k)
    mass, S = pieces(w, A)
    arcm = [w[i][:, None] * w[(i + 1) % 3][None, :] * A[i] for i in range(3)]
    return float(sum((arcm[i] * u[i]).sum() for i in range(3)) + lam * mass.sum())

def tri_cons(v, k):
    w, A, u, lam = parts(v, k)
    mass, S = pieces(w, A)
    cov = u[0][:, :, None] + u[1][None, :, :] + u[2].T[:, None, :] + lam * S - 1
    return (mass * cov).ravel()

COVER = False   # --cover: lambda = 0, i.e. the fractional cover number (FracCoverT2 target: dual >= 1)

def run(k, mode, starts, seed):
    rng = np.random.default_rng(seed)
    bounds = [(0, 6.0)] * (3 * k) + [(0, 1)] * (3 * k * k) + [(0, 2.0)] * (3 * k * k) + [(0, 0.0) if COVER else (0, 2.0)]
    best = None
    for _ in range(starts):
        x0 = np.concatenate([rng.uniform(0.2, 3.5, 3 * k), rng.uniform(0, 1, 3 * k * k),
                             rng.uniform(0, 0.6, 3 * k * k), [rng.uniform(0, 0.5)]])
        r = minimize(dual, x0, args=(k,), method="SLSQP", bounds=bounds,
                     constraints=[dict(type="ineq", fun=lambda v: co.cons(v[:3 * k + 3 * k * k], k, mode)),
                                  dict(type="ineq", fun=tri_cons, args=(k,))],
                     options=dict(maxiter=800, ftol=1e-11))
        if co.cons(r.x[:3 * k + 3 * k * k], k, mode).min() < -1e-7 or tri_cons(r.x, k).min() < -1e-7: continue
        if best is None or r.fun < best.fun: best = r
    return best

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("k", type=int); ap.add_argument("mode", choices=["dir", "anti"])
    ap.add_argument("--starts", type=int, default=40); ap.add_argument("--seed", type=int, default=0); ap.add_argument("--show", action="store_true"); ap.add_argument("--cover", action="store_true")
    a = ap.parse_args()
    COVER = a.cover
    b = run(a.k, a.mode, a.starts, a.seed)
    out = dict(k=a.k, mode=a.mode, seed=a.seed, dual=None if b is None else b.fun, ratio=None if b is None else b.fun / (1.0 if COVER else 0.5), cover=COVER)
    if b is not None and a.show:
        w, A, u, lam = parts(b.x, a.k); out.update(w=np.round(w, 4).tolist(), A=np.round(A, 4).tolist(), lam=round(float(lam), 4))
    print(json.dumps(out))
