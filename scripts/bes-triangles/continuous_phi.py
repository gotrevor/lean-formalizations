#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""k-class graphon search for the circulation bound Phi (t = 1), with class-constant triangle
weights y[a,b,c] (a in V0, b in V1, c in V2) and class-constant potentials p.  For each class pair
with A > 0 the arc constraint is  y(arc) >= 1 + p_tail - p_head,  where y(arc) sums y over the
triangles through one arc, e.g. arc (a->b): sum_c y[a,b,c] w_c A12[b,c] A20[c,a].  Written as
A * (y(arc) - 1 - p_tail + p_head) >= 0 so absent arcs impose nothing.  Restricting y, p to be
class-constant gives an UPPER bound on the blow-up's Phi: a value < 3/2 is a candidate refutation.
Usage: continuous_phi.py K {dir,anti} [--starts N] [--seed S] [--show]"""
import argparse, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import minimize
spec = importlib.util.spec_from_file_location("cont", pathlib.Path(__file__).with_name("continuous.py"))
co = importlib.util.module_from_spec(spec); spec.loader.exec_module(co)

def run(k, mode, starts, seed):
    rng = np.random.default_rng(seed)
    ng = 3 * k + 3 * k * k
    def split(v): return v[:ng], v[ng:ng + 3 * k].reshape(3, k), v[ng + 3 * k:].reshape(k, k, k)
    def obj(v):
        g, p, y = split(v); w, A = co.unpack(g, k)
        T = np.einsum("a,b,c,ab,bc,ca->abc", w[0], w[1], w[2], A[0], A[1], A[2])
        return float((y * T).sum())
    def cons(v):
        g, p, y = split(v); w, A = co.unpack(g, k)
        out = [co.cons(g, k, mode)]
        y01 = np.einsum("abc,c,bc,ca->ab", y, w[2], A[1], A[2])   # load on one arc a->b
        y12 = np.einsum("abc,a,ca,ab->bc", y, w[0], A[2], A[0])
        y20 = np.einsum("abc,b,ab,bc->ca", y, w[1], A[0], A[1])
        out.append((A[0] * (y01 - 1 - p[0][:, None] + p[1][None, :])).ravel())
        out.append((A[1] * (y12 - 1 - p[1][:, None] + p[2][None, :])).ravel())
        out.append((A[2] * (y20 - 1 - p[2][:, None] + p[0][None, :])).ravel())
        return np.concatenate(out)
    bounds = [(0, 6)] * (3 * k) + [(0, 1)] * (3 * k * k) + [(-6, 6)] * (3 * k) + [(0, 8)] * (k ** 3)
    best = None
    for _ in range(starts):
        x0 = np.concatenate([rng.uniform(0.2, 3.5, 3 * k), rng.uniform(0, 1, 3 * k * k), rng.uniform(-1, 1, 3 * k), rng.uniform(0, 2, k ** 3)])
        r = minimize(obj, x0, method="SLSQP", bounds=bounds, constraints=[dict(type="ineq", fun=cons)], options=dict(maxiter=1000, ftol=1e-10))
        if not r.success or cons(r.x).min() < -1e-7: continue
        if best is None or r.fun < best.fun: best = r
    return best, split

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("k", type=int); ap.add_argument("mode", choices=["dir", "anti"])
    ap.add_argument("--starts", type=int, default=100); ap.add_argument("--seed", type=int, default=0); ap.add_argument("--show", action="store_true")
    a = ap.parse_args(); b, split = run(a.k, a.mode, a.starts, a.seed)
    out = dict(k=a.k, mode=a.mode, starts=a.starts, seed=a.seed, phi=None if b is None else b.fun)
    if b is not None and a.show:
        g, p, y = split(b.x); w, A = co.unpack(g, a.k)
        out.update(w=np.round(w, 3).tolist(), A=np.round(A, 3).tolist(), p=np.round(p, 3).tolist(), y=np.round(y, 3).tolist())
    print(json.dumps(out))
