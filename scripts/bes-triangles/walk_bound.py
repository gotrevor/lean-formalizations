#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Walk bound W(G) <= Psi5(G): the Psi5 dual restricted to random-walk circulations.

f = f_fwd + f_bwd with f_fwd(u->v) = b_u (b_u o_u = sum_{w->u} b_w: b o is a stationary measure of the
forward walk) and f_bwd(u->v) = a_v (a_v io_v = sum_{v->y} a_y: backward walk); capacities beta = b,
alpha = a, so a_x + b_x <= lambda_{part x}, sum lambda = 1.  W = max t |f| = t (sum o b + sum io a).
Usage: walk_bound.py anti|fx | search T X Y Z [--iters N] [--seed S]
"""
import sys, json, importlib.util, pathlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def scc_arcs(nv, arcs):
    """Arcs inside strong components (a circulation lives there anyway)."""
    out = [[] for _ in range(nv)]; inn = [[] for _ in range(nv)]
    for u, v in arcs: out[u].append(v); inn[v].append(u)
    def reach(s, adj):
        seen = {s}; st = [s]
        while st:
            for w in adj[st.pop()]:
                if w not in seen: seen.add(w); st.append(w)
        return seen
    fw = [reach(v, out) for v in range(nv)]
    return [(u, v) for u, v in arcs if u in fw[v]]

def walk(H, t, ret=False):
    nv, arcs, _ = ph.arcs_and_triangles(H)
    arcs = scc_arcs(nv, arcs)
    x0, y0, _ = H[:3]; part = [0 if v < x0 else 1 if v < x0 + y0 else 2 for v in range(nv)]
    io = np.zeros(nv); o = np.zeros(nv)
    for u, v in arcs: o[u] += 1; io[v] += 1
    n = 2 * nv + 3                      # a (nv), b (nv), lambda (3)
    Aeq = lil_matrix((2 * nv + 1, n)); beq = np.zeros(2 * nv + 1)
    for xv in range(nv):
        Aeq[xv, nv + xv] = -o[xv]; Aeq[nv + xv, xv] = -io[xv]
    for u, v in arcs:
        Aeq[v, nv + u] += 1             # sum_{w->v} b_w - o_v b_v = 0
        Aeq[u, v] += 1                  # sum_{u->y} a_y - io_u a_u = 0
    Aeq[2 * nv, 2 * nv:] = 1; beq[2 * nv] = 1
    A = lil_matrix((nv, n))
    for xv in range(nv):
        A[xv, xv] = 1; A[xv, nv + xv] = 1; A[xv, 2 * nv + part[xv]] = -1
    c = -t * np.concatenate([io, o, np.zeros(3)])
    r = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(nv), A_eq=Aeq.tocsr(), b_eq=beq, bounds=[(0, None)] * n, method="highs")
    return (-r.fun, r.x) if ret else -r.fun

if __name__ == "__main__":
    a = sys.argv[1]
    if a in ("anti", "fx"):
        H = ph.anti234() if a == "anti" else ph.fx_t2_p3()
        print(json.dumps(dict(walk=walk(H, 2), psi5=ph.psi4(H, 2, True), phi=ph.phi(H, 2)[0])))
    else:
        t, x, y, z = map(int, sys.argv[2:6])
        iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 3000
        seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
        ph.OBJ = walk
        best, H = ph.search(t, [x, y, z], iters, seed)
        HH = [x, y, z] + H[3:]
        print(json.dumps(dict(t=t, s=[x, y, z], walk=round(best, 4), psi5=round(ph.psi4(HH, t, True), 4), H=H[3:])))
