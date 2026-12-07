#!/usr/bin/env -S uv run --quiet --with python-sat --with numba --with numpy python3
"""Single-block 3-event roots: every deficient 3 of the second copy of Y'3Y'3 (run after the opening
2, deficient = bare run curl < 3) lies in ONE block of consecutive 3s, so one crossing cube could
support them all.  These are the hard core of `ShortStartSecondSeparatorFree`.

Usage: single_block.py list QMAX
       single_block.py threshold q NMIN NMAX STEP W   (shortest start writing 2Y'3Y'3 per single-
                                                         block root, pattern at g in [n, n+W]; SAT)
"""
import sys
import numpy as np
from c22_entry import curl
from second_sep_sat import roots, solve


def blocks(Y):
    q = len(Y) + 1
    run = Y + [3] + Y + [3]
    R = np.array(run, np.int64)
    D = [j for j in range(q, 2 * q) if run[j] == 3 and curl(R, j) < 3]
    out, j = [], q
    while j < 2 * q:
        if run[j] == 3:
            k = j
            while k < 2 * q and run[k] == 3:
                k += 1
            if any(j <= d < k for d in D):
                out.append((j, k))
            j = k
        else:
            j += 1
    return out


def single(q):
    return [Y for Y in roots(q) if len(blocks(Y)) == 1]


def support(w, g, q):
    """(period, run start, run length) of each cube supporting the final 3 at g + 2q."""
    e = g + 2 * q
    out = []
    for r in range(1, e // 3 + 1):
        if all(w[t] == w[t - r] for t in range(e - 2 * r, e)):
            t0 = e - 1
            while t0 - 1 - r >= 0 and w[t0 - 1] == w[t0 - 1 - r]:
                t0 -= 1
            out.append((r, t0 - r, e - (t0 - r)))
    return out


if __name__ == "__main__":
    if sys.argv[1] == "list":
        for q in range(4, int(sys.argv[2]) + 1):
            S = single(q)
            print(f"q={q}: {len(S)} single-block roots, e.g. " +
                  ", ".join("".join(map(str, Y)) + f" {blocks(Y)}" for Y in S[:4]), flush=True)
    elif sys.argv[1] == "threshold":
        q, nmin, nmax, step, W = map(int, sys.argv[2:7])
        for Y in single(q):
            pat = [2] + Y + [3] + Y + [3]
            hit = None
            for n in range(nmin, nmax + 1, step):
                for g in range(n, n + W + 1):
                    w = solve(n, g, pat)
                    if w:
                        hit = (n, g, [int(c) for c in w]); break
                if hit: break
            tag = "".join(map(str, Y))
            if hit:
                n, g, w = hit
                print(f"q={q} Y'={tag}: first SAT start n={n} g={g} support {support(w, g, q)} "
                      f"orbit {''.join(map(str, w))}", flush=True)
            else:
                print(f"q={q} Y'={tag}: UNSAT for n in [{nmin}, {nmax}] step {step}, g <= n+{W}", flush=True)
