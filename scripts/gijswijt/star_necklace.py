#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Self-curling necklaces (SCN).  In the reduced configuration of CLSW Conj. 22,
V[:3p-1] = Z'2Z'2Z' is p-periodic, B = Z'2 is primitive, and every letter of the third block (and
V[2p-1]) is generated.  A cube suffix of period z >= p/2 inside the p-periodic region would give
B a period gcd(z, p) < p (Fine-Wilf), so every curl there is read off the necklace B:
    B[t] = 3  iff  some cube of period z < p/2 ends just before t in B^infinity (cyclically),
    and no 4th power of period z < p/2 ends there.
This script enumerates all binary words B in {2,3}^p (DFS with pruning) and counts those that
satisfy the SCN condition at every t; optionally only primitive ones.  If none exist for a p, no
reduced configuration with that p exists.
Pruning (sound): at prefix length t, a visible cube (3z <= t, z < p/2) forces B[t] = 3 and a visible
4th power kills the branch; a 3 with no visible cube needs B[:t] to have a period z with
t/3 < z < p/2 (the cube must wrap around the end of B).
Usage: ./star_necklace.py PLO PHI [lyndon|par]   (lyndon: one representative per necklace;
par: same, split across cores)"""
import sys
import numpy as np
from numba import njit, prange


@njit(cache=True)
def maxpow_lin(B, t, zmax):
    # max exponent k of a suffix power of B[:t] with period z < zmax, fully visible (k z <= t)
    best = 1
    for z in range(1, min(zmax, t // 2 + 1)):
        k = 1
        while (k + 1) * z <= t:
            ok = True
            for i in range(z):
                if B[t - (k + 1) * z + i] != B[t - z + i]: ok = False; break
            if not ok: break
            k += 1
        if k > best: best = k
    return best


@njit(cache=True)
def wrap_ok(B, t, p):
    # B[:t] has a period z with t < 3z and 2z < p (needed for a wrapping cube ending at t)
    for z in range(t // 3 + 1, (p + 1) // 2):
        if 2 * z >= p: break
        if z >= t: return True
        ok = True
        for i in range(t - z):
            if B[i] != B[i + z]: ok = False; break
        if ok: return True
    return False


@njit(cache=True)
def cyc_check(B, p):
    # full cyclic SCN check: for each t, max exponent of a power of period z < p/2 ending at t
    W = np.zeros(3 * p, np.int64)
    for i in range(3 * p): W[i] = B[i % p]
    for t in range(p):
        e = 2 * p + t  # W[:e] ends just before position t (cyclically)
        best = 1
        for z in range(1, (p + 1) // 2):
            if 2 * z >= p: break
            k = 1
            while (k + 1) * z <= e:
                ok = True
                for i in range(z):
                    if W[e - (k + 1) * z + i] != W[e - z + i]: ok = False; break
                if not ok: break
                k += 1
                if k >= 4: break
            if k > best: best = k
        if best >= 4: return False
        want = 3 if best == 3 else 2
        if B[t] != want: return False
    return True


@njit(cache=True)
def is_primitive(B, p):
    for d in range(1, p):
        if p % d: continue
        ok = True
        for i in range(p - d):
            if B[i] != B[i + d]: ok = False; break
        if ok: return False
    return True


@njit(cache=True)
def search(p, maxout):
    B = np.zeros(p, np.int64)
    out = np.zeros((maxout, p), np.int64)
    nout = 0; nodes = 0
    # iterative DFS: choice[t] in {0: try 2, 1: try 3, 2: exhausted}
    choice = np.zeros(p + 1, np.int64)
    t = 0
    zmax = (p + 1) // 2
    while t >= 0:
        if t == p:
            if cyc_check(B, p) and is_primitive(B, p):
                if nout < maxout:
                    for i in range(p): out[nout, i] = B[i]
                nout += 1
            t -= 1
            continue
        c = choice[t]
        if c >= 2:
            choice[t] = 0; t -= 1; continue
        choice[t] = c + 1
        letter = 2 + c
        nodes += 1
        mp = maxpow_lin(B, t, zmax)
        if mp >= 4: continue
        if mp == 3 and letter == 2: continue
        if letter == 3 and mp < 3 and not wrap_ok(B, t, p): continue
        B[t] = letter
        t += 1
        choice[t] = 0
    return nout, nodes, out


@njit(cache=True)
def search_lyndon(p, maxout):
    # same DFS, restricted to Lyndon words (one representative per primitive necklace) via the
    # Fredricksen-Kessler-Maiorana prenecklace rule: next letter >= B[t - L]
    B = np.zeros(p, np.int64)
    out = np.zeros((maxout, p), np.int64)
    nout = 0; nodes = 0
    choice = np.zeros(p + 1, np.int64)
    Ls = np.zeros(p + 1, np.int64)
    Ls[0] = 1
    t = 0
    zmax = (p + 1) // 2
    while t >= 0:
        if t == p:
            if Ls[p] == p and cyc_check(B, p):
                if nout < maxout:
                    for i in range(p): out[nout, i] = B[i]
                nout += 1
            t -= 1
            continue
        c = choice[t]
        if c >= 2:
            choice[t] = 0; t -= 1; continue
        choice[t] = c + 1
        letter = 2 + c
        L = Ls[t]
        if t >= 1:
            ref = B[t - L]
            if letter < ref: continue
            newL = L if letter == ref else t + 1
        else:
            newL = 1
        nodes += 1
        mp = maxpow_lin(B, t, zmax)
        if mp >= 4: continue
        if mp == 3 and letter == 2: continue
        if letter == 3 and mp < 3 and not wrap_ok(B, t, p): continue
        B[t] = letter
        Ls[t + 1] = newL
        t += 1
        choice[t] = 0
    return nout, nodes, out


@njit(cache=True)
def lyndon_dfs(p, B0, k, L0, collect, out_pref, out_L):
    # DFS over Lyndon-prefix extensions of B0[:k]; if collect > 0, stop at depth collect and
    # record prefixes (for parallel splitting); else run to the end and count self-curling words
    B = np.zeros(p, np.int64)
    for i in range(k): B[i] = B0[i]
    choice = np.zeros(p + 1, np.int64)
    Ls = np.zeros(p + 1, np.int64)
    Ls[k] = L0
    t = k
    zmax = (p + 1) // 2
    nout = 0; nodes = 0; found = -1
    while t >= k:
        if (collect > 0 and t == collect) or t == p:
            if collect > 0:
                for i in range(t): out_pref[nout, i] = B[i]
                out_L[nout] = Ls[t]
                nout += 1
            elif Ls[p] == p and cyc_check(B, p):
                nout += 1
                for i in range(p): out_pref[0, i] = B[i]
            t -= 1
            continue
        c = choice[t]
        if c >= 2:
            choice[t] = 0; t -= 1; continue
        choice[t] = c + 1
        letter = 2 + c
        L = Ls[t]
        if t >= 1:
            ref = B[t - L]
            if letter < ref: continue
            newL = L if letter == ref else t + 1
        else:
            newL = 1
        nodes += 1
        mp = maxpow_lin(B, t, zmax)
        if mp >= 4: continue
        if mp == 3 and letter == 2: continue
        if letter == 3 and mp < 3 and not wrap_ok(B, t, p): continue
        B[t] = letter
        Ls[t + 1] = newL
        t += 1
        choice[t] = 0
    return nout, nodes


@njit(parallel=True, cache=True)
def par_search(p, depth):
    pref = np.zeros((1 << 20, p), np.int64); Lp = np.zeros(1 << 20, np.int64)
    B0 = np.zeros(p, np.int64)
    m, _ = lyndon_dfs(p, B0, 0, 1, depth, pref, Lp)
    cnt = np.zeros(m, np.int64); nod = np.zeros(m, np.int64)
    ex = np.zeros((m, p), np.int64)
    for j in prange(m):
        o = np.zeros((1, p), np.int64); dummy = np.zeros(1, np.int64)
        c, nd = lyndon_dfs(p, pref[j], depth, Lp[j], 0, o, dummy)
        cnt[j] = c; nod[j] = nd
        if c > 0:
            for i in range(p): ex[j, i] = o[0, i]
    return cnt, nod, ex


def main():
    if len(sys.argv) > 3 and sys.argv[3] == "par":
        for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
            cnt, nod, ex = par_search(p, min(p, 26))
            hits = [''.join(map(str, ex[j])) for j in np.nonzero(cnt)[0]]
            print(f"p={p}: self-curling Lyndon words: {int(cnt.sum())}; DFS nodes {int(nod.sum())}; {hits[:3]}", flush=True)
        return
    lyn = len(sys.argv) > 3 and sys.argv[3] == "lyndon"
    for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        if lyn:
            n, nodes, out = search_lyndon(p, 20)
            ex = [''.join(map(str, out[i])) for i in range(min(n, 3))]
            print(f"p={p}: self-curling Lyndon words (one per primitive necklace): {n}; DFS nodes {nodes}; {ex}", flush=True)
            continue
        n, nodes, out = search(p, 20)
        ex = [''.join(map(str, out[i])) for i in range(min(n, 3))]
        print(f"p={p}: primitive self-curling necklaces (all rotations counted): {n}; DFS nodes {nodes}; e.g. {ex}", flush=True)


if __name__ == "__main__":
    main()
