#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Blow up a k-class graphon (w, A) to an integer cluster at scale t: class sizes round(w t),
densities by circulant patterns, then greedy repair (add edges) until the cluster condition holds.
Reports tau, Phi and vertex-level Psi.  Usage: blowup.py JSON T   (JSON with w, A as printed by
continuous*.py --show)"""
import sys, json, importlib.util, pathlib
import numpy as np
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def build(w, A, t):
    k = len(w[0]); sz = [[int(round(w[p][c] * t)) for c in range(k)] for p in range(3)]
    s = [sum(r) for r in sz]
    starts = [np.cumsum([0] + r[:-1]).tolist() for r in sz]
    E = [np.zeros((s[i], s[(i + 1) % 3]), dtype=int) for i in range(3)]
    for i in range(3):
        j = (i + 1) % 3
        for a in range(k):
            for b in range(k):
                na, nb = sz[i][a], sz[j][b]; d = A[i][a][b]
                if na == 0 or nb == 0: continue
                deg = int(round(d * nb))
                for u in range(na):
                    for r in range(deg):
                        E[i][starts[i][a] + u, starts[j][b] + (u * deg + r) % nb] = 1
    return s, E

def repair(s, E, t):
    added = 0
    while True:
        bad = None
        for i in range(3):
            o = E[i].sum(axis=1); io = E[(i - 1) % 3].sum(axis=0)
            for u in range(s[i]):
                if o[u] + io[u] < s[(i + 1) % 3] + t: bad = (i, u); break
            if bad: break
        if not bad: return added
        i, u = bad
        # add the out-arc or in-arc that creates the fewest new triangles
        best = None
        j, h = (i + 1) % 3, (i - 1) % 3
        for v in range(s[j]):
            if not E[i][u, v]:
                c = int((E[j][v] * E[h][:, u]).sum())     # triangles u->v->z->u
                if best is None or c < best[0]: best = (c, "out", v)
        for z in range(s[h]):
            if not E[h][z, u]:
                c = int((E[i][u] * E[j][:, z]).sum())
                if best is None or c < best[0]: best = (c, "in", z)
        if best[1] == "out": E[i][u, best[2]] = 1
        else: E[h][best[2], u] = 1
        added += 1

if __name__ == "__main__":
    obj = json.loads(sys.argv[1]); t = int(sys.argv[2])
    s, E = build(obj["w"], obj["A"], t); added = repair(s, E, t)
    H = (s[0], s[1], s[2], E[0].tolist(), E[1].tolist(), E[2].tolist())
    assert ph.is_cluster(H, t)
    phi, nT = ph.phi(H, t); psi = ph.psi(H, t); psi2 = ph.psi2(H, t); psi4 = ph.psi4(H, t); psi5 = ph.psi4(H, t, True)
    print(json.dumps(dict(t=t, sizes=s, added=added, tau=nT, tau_t3=round(nT / t**3, 4), phi_t3=round(phi / t**3, 4), psi_t3=round(psi / t**3, 4), psi2_t3=round(psi2 / t**3, 4), psi4_t3=round(psi4 / t**3, 4), psi5_t3=round(psi5 / t**3, 4),
                          unbalanced=max(s) - min(s) >= t)))
