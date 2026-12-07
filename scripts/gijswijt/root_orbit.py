#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Conjecture 22's open case is about ONE orbit per root: the orbit of E = Y'3Y'3Y'.

In the reduced configuration the 3-event is `ext S s = E`, so every later letter is a letter of
the orbit of E (`ext_ext`), whatever the start S was.  For every root Y' (curl(E) = 2, letters
{2,3}, q = |Y'| + 1) this runs the orbit of E until death (curl 1 or >= 4) or the cap and reports

  word:   the first g >= 2q with V[g : g+2q+1] = 2 Y'3Y' 3 (the SAME Y'), the window the 2-event
          forces at p - 1 (`reduced_second_copy_threes`);
  event:  the first p > 2q with 2 :: V[:3p-1] = R^3, |R| = p (the 2-event itself);
  capped: still alive at the cap.

Usage: root_orbit.py Q1 Q2 [CAP]
"""
import sys
import numpy as np
from numba import njit, prange
from c22_entry import curl


@njit(cache=True)
def run(Y, cap):
    q = len(Y) + 1
    n = 3 * q - 1
    V = np.zeros(n + cap + 1, np.int64)
    for t in range(n):
        V[t] = 3 if t % q == q - 1 else Y[t % q]
    end = n
    while end < n + cap:
        k = curl(V, end)
        if k == 1 or k >= 4:
            break
        V[end] = k
        end += 1
    return V, end


@njit(cache=True)
def word_at(V, end, Y, g0):
    """First g >= g0 with V[g : g+2q+1] = 2 Y 3 Y 3 inside V[:end]; else -1."""
    q = len(Y) + 1
    for g in range(g0, end - 2 * q):
        if V[g] != 2 or V[g + q] != 3 or V[g + 2 * q] != 3:
            continue
        ok = True
        for k in range(q - 1):
            if V[g + 1 + k] != Y[k] or V[g + 1 + q + k] != Y[k]:
                ok = False
                break
        if ok:
            return g
    return -1


@njit(cache=True)
def two_event(V, end, pmin):
    """First p >= pmin with 2 :: V[:3p-1] a cube of period p (inside V[:end]); else -1."""
    for p in range(pmin, (end + 1) // 3 + 1):
        # W = 2 :: V, W[i] = V[i-1]; need W[i] = W[i+p] for i < 2p
        if V[p - 1] != 2 or V[2 * p - 1] != 2:
            continue
        ok = True
        for i in range(1, 2 * p):
            if V[i - 1] != V[i + p - 1]:
                ok = False
                break
        if ok:
            return p
    return -1


@njit(parallel=True, cache=True)
def sweep(q, cap):
    N = 1 << (q - 1)
    isroot = np.zeros(N, np.int8); g = np.full(N, -1, np.int64); p = np.full(N, -1, np.int64)
    length = np.zeros(N, np.int64); capped = np.zeros(N, np.int8)
    for code in prange(N):
        Y = np.zeros(q - 1, np.int64)
        for k in range(q - 1):
            Y[k] = 3 if (code >> k) & 1 else 2
        V, end = run(Y, cap)
        if curl(V, 3 * q - 1) != 2:
            continue
        isroot[code] = 1
        length[code] = end
        capped[code] = end >= 3 * q - 1 + cap
        g[code] = word_at(V, end, Y, 2 * q)
        p[code] = two_event(V, end, 2 * q + 1)
    return isroot, g, p, length, capped


if __name__ == "__main__":
    Q1, Q2 = int(sys.argv[1]), int(sys.argv[2])
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 5000
    for q in range(Q1, Q2 + 1):
        isroot, g, p, length, capped = sweep(q, cap)
        R = isroot == 1
        nw, ne, nc = int((g[R] >= 0).sum()), int((p[R] >= 0).sum()), int(capped[R].sum())
        L = length[R]
        ex = ""
        for name, arr in (("word", g), ("event", p)):
            hits = np.nonzero(R & (arr >= 0))[0]
            if len(hits):
                c = int(hits[0])
                ex += f" first {name}: Y'={''.join('3' if (c >> k) & 1 else '2' for k in range(q - 1))} at {int(arr[c])};"
        print(f"q={q}: roots {int(R.sum())}, word {nw}, event {ne}, capped {nc} (cap {cap}), "
              f"orbit length max {int(L.max())} mean {L.mean():.1f};{ex}", flush=True)
