#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Split bound S_rule(G) <= Psi5(G): the Psi5 dual with each vertex's in/out split FIXED by a rule.

alpha_x = lambda_i * th(x), beta_x = lambda_i * (1 - th(x)); the LP keeps lambda (3 numbers) and the
circulation f <= alpha_v + beta_u.  Rules for th(x) (the in-side share):
  harm   o/(io+o)            (kills p_x in theta*in + (1-theta)*out; harmonic-mean degree)
  small  1 if io < o, 0 if io > o, 1/2 on ties   (all weight on the smaller-degree side)
  half   1/2
Usage: split_bound.py RULE anti|fx | RULE search T X Y Z [--iters N] [--seed S]
"""
import sys, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

RULES = {"harm": lambda io, o: o / (io + o),
         "small": lambda io, o: 1.0 if io < o else 0.0 if io > o else 0.5,
         "half": lambda io, o: 0.5}

def split(H, t, rule, uniform=False):
    nv, arcs, _ = ph.arcs_and_triangles(H)
    x0, y0, _ = H[:3]; part = [0 if v < x0 else 1 if v < x0 + y0 else 2 for v in range(nv)]
    io = np.zeros(nv); o = np.zeros(nv)
    for u, v in arcs: o[u] += 1; io[v] += 1
    th = [RULES[rule](io[v], o[v]) if io[v] + o[v] else 0.5 for v in range(nv)]
    na = len(arcs); n = na + 3                       # f (na), lambda (3)
    Aeq = lil_matrix((nv + 1, n)); beq = np.zeros(nv + 1)
    for k, (u, v) in enumerate(arcs): Aeq[v, k] += 1; Aeq[u, k] -= 1
    Aeq[nv, na:] = 1; beq[nv] = 1
    if uniform:                                       # lambda fixed at 1/3 each (UniformVertexConjecture)
        Aeq = Aeq.tolil(); Aeq.resize((nv + 4, n)); beq = np.concatenate([beq, np.full(3, 1 / 3)])
        for i in range(3): Aeq[nv + 1 + i, na + i] = 1
    A = lil_matrix((na, n))
    for k, (u, v) in enumerate(arcs):                # f <= lam_{pv} th_v + lam_{pu} (1 - th_u)
        A[k, k] = 1; A[k, na + part[v]] -= th[v]; A[k, na + part[u]] -= 1 - th[u]
    c = -t * np.concatenate([np.ones(na), np.zeros(3)])
    r = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(na), A_eq=Aeq.tocsr(), b_eq=beq, bounds=[(0, None)] * n, method="highs")
    return -r.fun

if __name__ == "__main__":
    rule, a = sys.argv[1], sys.argv[2]
    if a in ("anti", "fx"):
        H = ph.anti234() if a == "anti" else ph.fx_t2_p3()
        print(json.dumps(dict(rule=rule, split=split(H, 2, rule), psi5=ph.psi4(H, 2, True))))
    else:
        t, x, y, z = map(int, sys.argv[3:7])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 3000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        ph.OBJ = lambda H, t: split(H, t, rule)
        best, H = ph.search(t, [x, y, z], iters, seed)
        HH = [x, y, z] + H[3:]
        print(json.dumps(dict(rule=rule, t=t, s=[x, y, z], split=round(best, 4), psi5=round(ph.psi4(HH, t, True), 4), H=H[3:])))
