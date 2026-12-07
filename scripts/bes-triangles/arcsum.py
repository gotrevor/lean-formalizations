#!/usr/bin/env -S uv run --quiet --with numpy --with scipy python3
"""Arc-sum bounds L_i = sum over class-i arcs u -> v of (io(u) - m(v))_+  (each <= tau), and a local
search minimising max_i L_i or mean_i L_i over clusters of a cell.  io = in-degree, m = missing
out-neighbours.  Usage: arcsum.py T X Y Z {max,mean} [--iters N] [--seed S]"""
import sys, json, random, importlib.util, pathlib
import numpy as np
spec = importlib.util.spec_from_file_location("phi", pathlib.Path(__file__).with_name("phi.py"))
ph = importlib.util.module_from_spec(spec); spec.loader.exec_module(ph)

def Ls(H):
    s = list(H[:3]); E = [np.array(e) for e in H[3:]]
    o = [E[i].sum(axis=1) for i in range(3)]                  # out-degree of V_i vertices
    io = [E[(i - 1) % 3].sum(axis=0) for i in range(3)]       # in-degree of V_i vertices
    m = [s[(i + 1) % 3] - o[i] for i in range(3)]
    out = []
    for i in range(3):
        j = (i + 1) % 3
        val = np.maximum(io[i][:, None] - m[j][None, :], 0)
        out.append(int((val * E[i]).sum()))
    return out

def tau(H):
    E = [np.array(e) for e in H[3:]]
    return int(np.einsum("ij,jk,ki->", E[0], E[1], E[2]))

if __name__ == "__main__":
    t, x, y, z = map(int, sys.argv[1:5]); mode = sys.argv[5]
    iters = int(sys.argv[sys.argv.index("--iters") + 1]) if "--iters" in sys.argv else 20000
    seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 0
    rng = random.Random(seed); agg = max if mode == "max" else (lambda L: sum(L) / 3)
    full = lambda r, c: [[1] * c for _ in range(r)]
    H = [x, y, z, full(x, y), full(y, z), full(z, x)]; shapes = [(x, y), (y, z), (z, x)]
    cur = agg(Ls(H)); best = (cur, json.loads(json.dumps(H)))
    for it in range(iters):
        i = rng.randrange(3); r, c = shapes[i]; u, v = rng.randrange(r), rng.randrange(c)
        H[3 + i][u][v] ^= 1
        if not ph.is_cluster(H, t): H[3 + i][u][v] ^= 1; continue
        val = agg(Ls(H)); temp = max(0.05, 3 * (1 - it / iters))
        if val <= cur or rng.random() < np.exp((cur - val) / temp):
            cur = val
            if val < best[0]: best = (val, json.loads(json.dumps(H)))
        else: H[3 + i][u][v] ^= 1
    print(json.dumps(dict(t=t, s=[x, y, z], mode=mode, best=best[0], L=Ls(best[1]), tau=tau(best[1]), H=best[1][3:])))
