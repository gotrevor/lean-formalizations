#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Conjecture 22's reduced configuration contains `entryWord (Y'3)` = 2 Y'3Y'3Y' at position p - 1
(the later 2-event's period copies the 3-event prefix).  For every root Y' in {2,3}^(q-1) with
curl(Y'3Y'3Y') = 2, does the bare word 2 Y'3Y'3Y' have a position i >= 1 whose curl exceeds its
letter (entryContra)?  Prints the roots that have none.  With `late`, only positions i >= q - 1 count (covers the
case p < |S| too, since |S| - p + 1 <= q - 1).  With `witness` (implies `late`), also split the
survivors by the support of the generated 3 at p + 2q - 1 (`reduced_second_copy_witness_gt`: its cube
has period r > q).  q < r < 2q forces Y' to have period d = r - q with Y'[d-1] = 2 and 3d > q - 1;
count survivors admitting no such d, which need r >= 2q (support reaching >= 4q letters into Z).
With `run` (implies `late`), test each short support period q < r < 2q against the
known word X = 2 :: orbit(E) (the copy at p - 1): the cube comparisons inside X must hold, and
the r-run then continues j steps writing only 3s (a cube ends at each step), breaks, and has
j < r (no 4th power).  Count survivors with no feasible short r (support must be >= 2q); the
second count also requires the known context u^3 + X to have no position past p - 1 whose bare
curl exceeds the orbit letter there.
Usage: c22_entry.py QMAX [late|witness|run]"""
import sys
import numpy as np
from numba import njit, prange
from ladder_next import curl


@njit(cache=True)
def check(q, code, k0):
    # build V = Y'3Y'3Y' with Y' from bits of code (bit 1 -> 3)
    L = 3 * q - 1
    W = np.zeros(L + 1, np.int64)
    W[0] = 2
    for t in range(L):
        k = t % q
        if k == q - 1:
            W[1 + t] = 3
        else:
            W[1 + t] = 3 if (code >> k) & 1 else 2
    if curl(W[1:], L) != 2:
        return -1          # not a 3-event root
    for i in range(max(1, k0), L + 1):
        if curl(W, i) > W[i]:
            return 1       # contradiction
    return 0               # no contradiction


@njit(cache=True)
def short_witness(q, code):
    # some d in ((q-1)/3, q-1] with Y' of period d and Y'[d-1] = 2 (d = q-1: Y' ends in 2)
    for d in range(1, q):
        if 3 * d <= q - 1:
            continue
        if (code >> (d - 1)) & 1:
            continue
        ok = True
        for j in range(d, q - 1):
            if ((code >> j) & 1) != ((code >> (j - d)) & 1):
                ok = False; break
        if ok:
            return True
    return False


@njit(cache=True)
def short_run_feasible(q, code, use_ctx):
    L = 3*q-1; N = L+4*q+8
    X = np.zeros(N+1, np.int64); X[0] = 2
    for t in range(L):
        k = t % q
        X[1+t] = 3 if (k == q-1 or (code >> k) & 1) else 2
    n = 1+L
    while n < N+1:
        c = curl(X[1:], n-1)
        if c == 1 or c >= 4: break
        X[n] = c; n += 1
    return support_feasible(X, n, q, use_ctx)


@njit(cache=True)
def support_feasible(X, n, q, use_ctx):
    # X[0] = 2 at m - 1, X[1:2q] = Y'3Y', X[:n] known orbit letters from m - 1 on
    for r in range(q+1, 2*q):
        ok = True
        for t in range(max(2*q-2*r, r), 2*q):
            if X[t] != X[t-r]: ok = False; break
        if not ok: continue
        j = 0
        while 2*q+j < n and X[2*q+j] == X[2*q+j-r]: j += 1
        if 2*q+j >= n: return True
        good = j < r
        for i in range(j+1):
            if X[2*q+i] != 3: good = False; break
        if not good: continue
        if not use_ctx: return True
        # context: the cube u^3 is known from its last r letters; history only raises curl
        off = 3*r - 2*q
        K = np.zeros(off+n, np.int64)
        for i in range(off):
            x = i - off
            while x < 0: x += r
            K[i] = X[x]
        for t in range(n): K[off+t] = X[t]
        bad = False
        for t in range(1, n):
            if curl(K, off+t) > X[t]: bad = True; break
        if not bad: return True
    return False


@njit(parallel=True, cache=True)
def sweep(q, k0):
    N = 1 << (q - 1)
    out = np.zeros(N, np.int64)
    for c in prange(N):
        out[c] = check(q, c, k0)
    return out


if __name__ == "__main__":
    for q in range(1, int(sys.argv[1]) + 1):
        mode = sys.argv[2:3]
        out = sweep(q, (q - 1) if mode in (["late"], ["witness"], ["run"]) else 1)
        roots = int((out >= 0).sum()); bad = np.where(out == 0)[0]
        if mode == ["witness"]:
            far = [c for c in bad if not short_witness(q, c)]
            print(f"q={q}: roots {roots}, late survivors {len(bad)}, needing r >= 2q {len(far)}", flush=True)
            continue
        if mode == ["run"]:
            a = sum(1 for c in bad if not short_run_feasible(q, c, False))
            b = sum(1 for c in bad if not short_run_feasible(q, c, True))
            print(f"q={q}: roots {roots}, late survivors {len(bad)}, no feasible short support: run {a}, run+context {b}", flush=True)
            continue
        ex = []
        for c in bad[:5]:
            ex.append("".join("3" if (c >> k) & 1 else "2" for k in range(q - 1)) + "3")
        print(f"q={q}: 3-event roots {roots}, without local contradiction {len(bad)} e.g. {ex}", flush=True)
