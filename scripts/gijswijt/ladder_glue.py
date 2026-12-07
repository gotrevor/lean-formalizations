#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""CNC's necklace ladder as a recursion (Lean: `glue`, `ladderWord`, BoundedCubes.lean).

glue(L, q): U = L rotated by q, V = U rotated by q; the word is U^3 then V^3 from its q-th letter,
cut to period 6|L| - 3q (V^3 overlaps U^3 by q and wraps onto its start by 2q).  From (2223, 2) this
gives 4, 21, 114, 621, 3384, 18441, ...

Usage:
  ladder_glue.py chain K        build K levels, check each self-generates (orbit of R^2 replays R)
  ladder_glue.py teeth          perturb a 3384-word in three places; each must fail
  ladder_glue.py children P [FILE]
                                two-cube children (any rotation, overlaps <= P) of the SAT necklaces
                                listed in FILE (saved necklace_sat.py output; default
                                necklace_sat.out) with period <= P, plus 4/13/21
"""
import ast
import sys
import numpy as np
from ladder_next import run


def rot(L, n):
    n %= len(L)
    return L[n:] + L[:n]


def glue(L, q):
    U = rot(L, q)
    V = rot(U, q)
    return (U * 3 + (V * 3)[q:])[: 6 * len(L) - 3 * q]


def ladder(K):
    L, M = "2223", "2"
    out = [L]
    for _ in range(K - 1):
        L, M = glue(L, len(M)), L
        out.append(L)
    return out


def selfgen(C):
    """(letters written after C^2 before death or cap, first index where they differ from C)."""
    P = len(C)
    s = np.array([int(c) for c in C + C], np.int64)
    L, V = run(s, P + 5)
    out = V[2 * P : L]
    mism = next((i for i in range(min(len(out), P)) if out[i] != int(C[i])), None)
    if mism is None and len(out) < P:
        mism = len(out)
    return L - 2 * P, mism


def rotin(a, b):
    return len(a) == len(b) and a in b + b


def two_cube_children(U0, maxo):
    p = len(U0)
    out = []
    for r in range(p):
        U = rot(U0, r)
        U3 = U * 3
        for a in range(p):
            V3 = rot(U0, a) * 3
            for oi in range(1, maxo):
                if V3[:oi] != U3[3 * p - oi :]:
                    continue
                C = U3 + V3[oi:]
                for ow in range(1, maxo):
                    L = 6 * p - oi - ow
                    if C[L:] != C[: 6 * p - oi - L]:
                        continue
                    Cc = C[:L]
                    if any(Cc == Cc[:d] * (L // d) for d in range(1, L) if L % d == 0):
                        continue
                    out.append((oi, ow, Cc))
    return out


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "chain":
        for w in ladder(int(sys.argv[2])):
            tail, mism = selfgen(w)
            print(f"level p={len(w)}: self-generates={mism is None} (letters after R^2: {tail})", flush=True)
    elif mode == "teeth":
        C = ladder(5)[-1]
        for i in [5, 1000, 3000]:
            D = C[:i] + ("3" if C[i] == "2" else "2") + C[i + 1 :]
            tail, mism = selfgen(D)
            print(f"perturbed at {i}: first mismatch {mism} (must not be None)", flush=True)
    elif mode == "children":
        P = int(sys.argv[2])
        neck = {4: ["2223"], 13: ["2223222322233"], 21: ["222322232232223222323"]}
        for l in open(sys.argv[3] if len(sys.argv) > 3 else "necklace_sat.out"):
            p = int(l.split(":")[0][2:])
            ws = ast.literal_eval(l.split("necklace(s) ")[1])
            if ws and p <= P:
                neck[p] = ws
        for p in sorted(neck):
            for U in neck[p]:
                res = {}
                for oi, ow, C in two_cube_children(U, p + 1):
                    if selfgen(C)[1] is None:
                        key = next((k for k in res if rotin(C, k)), C)
                        res.setdefault(key, set()).add((oi, ow))
                print(f"parent {p} {U[:24]}...: self-generating children",
                      [(len(k), sorted(v)) for k, v in res.items()], flush=True)
