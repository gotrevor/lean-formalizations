#!/usr/bin/env -S uv run --quiet --with numpy python3
"""Replay the deletion game (deletion_game.py --max) on one real cluster, with its true state.

Parts V0 = X, V1 = Y, V2 = Z; arcs V_{j-1} -> V_j (X -> Y -> Z -> X); slack sigma(v) = deg(v) - |V_{j+1}|.
At each step the state is read off the current graph: m_j, M_j = min/max in-degree on V_j, t_j = min
slack on V_j.  Moves: delete the in-degree argmin of V_j (gain A_j) or argmax (gain B_j), with the
game's formulas.  A beam search maximises the summed formula gain.  This is the game with perfect
memory: if it stays below a target on a graph whose tau exceeds the target, the per-move gains (not
the adversary's freedom) are what is loose.  Also reports, along the best line, the exact tau(v) of
each deleted vertex.

Usage: game_on_graph.py FILE.json [--beam W]   (FILE from cluster.py --show)
"""
import sys, json
import numpy as np

def load(path):
    d = json.load(open(path))
    t = d["t"]; x, y, z = d["x"], d["y"], d["z"]
    N = x + y + z; A = np.zeros((N, N), dtype=np.int64)
    off = [0, x, x + y]
    for blk, (p, q) in (("XY", (0, 1)), ("YZ", (1, 2)), ("XZ", (0, 2))):
        for i, row in enumerate(d[blk]):
            for k, ch in enumerate(row):
                if ch == "1": A[off[p] + i, off[q] + k] = A[off[q] + k, off[p] + i] = 1
    part = np.array([0] * x + [1] * y + [2] * z)
    return t, A, part, d.get("best")

def state(A, part, alive):
    n = [int((alive & (part == j)).sum()) for j in range(3)]
    ind, sig = {}, {}
    for v in np.flatnonzero(alive):
        j = part[v]; prv = alive & (part == (j - 1) % 3); nxt = alive & (part == (j + 1) % 3)
        ind[v] = int(A[v, prv].sum()); sig[v] = int(A[v, prv].sum() + A[v, nxt].sum()) - n[(j + 1) % 3]
    return n, ind, sig

def tau_v(A, alive, v):
    nb = np.flatnonzero(alive & (A[v] == 1))
    return int(A[np.ix_(nb, nb)].sum()) // 2

def moves(A, part, alive):
    n, ind, sig = state(A, part, alive)
    if min(n) == 0: return []
    m = [min(ind[v] for v in ind if part[v] == j) for j in range(3)]
    M = [max(ind[v] for v in ind if part[v] == j) for j in range(3)]
    t = [min(sig[v] for v in sig if part[v] == j) for j in range(3)]
    out = []
    for j in range(3):
        p, q = (j - 1) % 3, (j + 1) % 3
        ga = m[j] * max(0, t[j] + m[p] - m[j])
        gb = max(0, n[q] + t[j] - M[j]) * max(0, t[q] + M[j] - M[q])
        vs = [v for v in ind if part[v] == j]
        out.append((ga, j, "A", min(vs, key=lambda v: ind[v])))
        out.append((gb, j, "B", max(vs, key=lambda v: ind[v])))
    return out

def beam(A, part, W):
    start = np.ones(len(part), dtype=bool)
    frontier = [(0, start, [])]; best = (0, [])
    while frontier:
        nxt = {}
        for g, alive, line in frontier:
            ms = moves(A, part, alive)
            if not ms:
                if g > best[0]: best = (g, line)
                continue
            for gain, j, kind, v in ms:
                a2 = alive.copy(); a2[v] = False
                key = a2.tobytes()
                cand = (g + gain, a2, line + [(j, kind, int(v), gain, tau_v(A, alive, v))])
                if key not in nxt or nxt[key][0] < cand[0]: nxt[key] = cand
        frontier = sorted(nxt.values(), key=lambda c: -c[0])[:W]
    return best

if __name__ == "__main__":
    W = int(sys.argv[sys.argv.index("--beam") + 1]) if "--beam" in sys.argv else 50
    t, A, part, best_tau = load(sys.argv[1])
    alive = np.ones(len(part), dtype=bool)
    tau = sum(tau_v(A, alive, v) for v in range(len(part))) // 3
    g, line = beam(A, part, W)
    print(json.dumps(dict(t=t, tau=tau, cpsat_best=best_tau, game_on_graph=g, target=1.5 * t ** 3,
                          steps=len(line), tau_of_deleted=sum(x[4] for x in line))))
    for j, kind, v, gain, tv in line:
        print(f"  del V{j} {kind} v{v}: formula {gain}  tau(v) {tv}")
