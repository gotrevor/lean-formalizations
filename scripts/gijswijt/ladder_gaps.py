#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Gap letters of two-cube necklace children (Lean: `secondBrick_gap`, `ladder_gap`, BoundedCubes.lean).

A child C of a parent necklace (period p) opens with a first brick U^3, U a rotation of the parent.
Seed with that brick alone and run bare along C^3: the first letter the orbit does not write is the
child's gap letter.  Then, in necklace context (C^4, the letter's copy at offset 2|C|), list every
witness of that letter: each period y whose curl-power ends there.  The law under test: the gap
letter's only witness is a square of the child's full period |C|.

Usage:
  ladder_gaps.py ladder K        the ladder words 21, 114, 621, ... (K levels) plus the 3384 lineage
  ladder_gaps.py tree P D        self-generating two-cube children of the necklaces of period <= P
                                 (4, 13, 21 built in), D generations deep
  ladder_gaps.py sat FILE D      necklaces from a `necklace_sat.py` output FILE: gap after every first
                                 brick (an opening cube of a smaller known necklace), then D generations
                                 of two-cube children
"""
import ast
import sys
import numpy as np
from ladder_next import curl
from ladder_glue import ladder, selfgen, rotin, two_cube_children


BASE = [(4, "2223"), (13, "2223222322233"), (21, "222322232232223222323")]


def arr(w):
    return np.array([int(c) for c in w], np.int64)


def first_gap(C, m):
    """First j >= m where the bare orbit seeded by C[:m] fails to follow C^3; None if it follows."""
    B = arr(C * 3)
    for j in range(m, 3 * len(C)):
        if curl(B, j) != B[j]:
            return j
    return None


def witnesses(C, j):
    """(curl, [(period, start relative to the copy holding letter j)]) in necklace context."""
    P = len(C)
    W = arr(C * 4)
    pos = 2 * P + j % P
    c = curl(W, pos)
    ws = []
    for y in range(1, pos // c + 1):
        if all(W[pos - c * y + t] == W[pos - y + t % y] for t in range((c - 1) * y)):
            ws.append((y, pos - c * y - 2 * P))
    return c, ws


def report(name, C, p):
    P = len(C)
    j = first_gap(C, 3 * p)
    if j is None:
        print(f"{name}: parent {p}: NO gap: the first brick ({3 * p} letters, {3 * p / P:.2f}p) "
              f"seeds the whole child", flush=True)
        return None
    c, ws = witnesses(C, j)
    only_full = [y for y, _ in ws] == [P]
    print(f"{name}: parent {p}: gap at offset {j} ({j / P:.2f}p), letter {C[j % P]}, curl {c}; "
          f"witnesses {ws[:6]}{'...' if len(ws) > 6 else ''}; ONLY-FULL-PERIOD={only_full}", flush=True)
    return only_full


def children(U, p):
    """Self-generating two-cube children of U, one entry per (necklace, decomposition)."""
    out = []
    for oi, ow, C in two_cube_children(U, p + 1):
        if selfgen(C)[1] is None:
            out.append((oi, ow, C))
    return out


def sat_necklaces(path):
    out = []
    for l in open(path):
        if "necklace(s) " in l:
            out += ast.literal_eval(l.split("necklace(s) ")[1].split("  |")[0])
    return out


def bricks(C, known):
    """(rotation, parent period) for each rotation of C opening with the cube of a known necklace."""
    out = []
    for r in range(len(C)):
        R = C[r:] + C[:r]
        for U in known:
            p = len(U)
            if 3 * p < len(R) and R[:p] * 3 == R[:3 * p] and rotin(R[:p], U):
                out.append((r, p))
    return out


def tree(gen, D):
    seen = [C for _, C in gen]
    for d in range(D):
        nxt = []
        for p, U in gen:
            for oi, ow, C in children(U, p):
                tag = next((i for i, k in enumerate(seen) if rotin(C, k)), None)
                if tag is None:
                    seen.append(C); tag = len(seen) - 1
                    nxt.append((len(C), C))
                report(f"gen {d + 1} child #{tag} p={len(C)} (oi={oi}, ow={ow})", C, p)
        gen = nxt
        print(f"generation {d + 1}: distinct new necklaces {sorted(len(C) for _, C in nxt)}", flush=True)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "ladder":
        lv = ladder(int(sys.argv[2]))
        for i in range(1, len(lv)):
            report(f"ladderWord p={len(lv[i])}", lv[i], len(lv[i - 1]))
    elif mode == "tree":
        P, D = int(sys.argv[2]), int(sys.argv[3])
        tree([(p, U) for p, U in BASE if p <= P], D)
    elif mode == "sat":
        neck = sat_necklaces(sys.argv[2])
        known = [U for _, U in BASE]
        for i, C in enumerate(neck):
            bs = bricks(C, known)
            if not bs:
                print(f"sat #{i} p={len(C)}: no rotation opens with a known necklace's cube", flush=True)
            for r, p in bs:
                report(f"sat #{i} p={len(C)} rot {r}", C[r:] + C[:r], p)
        tree([(len(C), C) for C in neck], int(sys.argv[3]))
