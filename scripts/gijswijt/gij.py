#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Explorer for Gijswijt's sequence and its higher-order relatives A^(m).

Notation follows van de Pol, "The Growth Rate of Gijswijt's Sequence" (JIS 2025):
  B^(m)_1 = m,  B^(m)_{t+1} = (B^(m)_t)^{m+1} S^(m)_t,  A^(m) = lim B^(m)_t,
  A^(m+1) = S^(m)_1 S^(m)_2 ...,  T^(m)_t = S^(m)_1 ... S^(m)_{t-1}.
"""
import sys

import numpy as np
from numba import njit


@njit(cache=True)
def zfunc(s):
    n = len(s)
    z = np.zeros(n, dtype=np.int64)
    if n == 0:
        return z
    z[0] = n
    l = 0
    r = 0
    for i in range(1, n):
        if i < r:
            z[i] = min(r - i, z[i - l])
        while i + z[i] < n and s[z[i]] == s[i + z[i]]:
            z[i] += 1
        if i + z[i] > r:
            l = i
            r = i + z[i]
    return z


@njit(cache=True)
def curling(a, n):
    """Curling number of a[:n] (1 for the empty string, per van de Pol)."""
    if n == 0:
        return 1
    rev = a[:n][::-1].copy()
    z = zfunc(rev)
    best = 1
    for l in range(1, n // 2 + 1):
        k = 1 + z[l] // l
        if k > best:
            best = k
    return best


@njit(cache=True)
def has_square_suffix(a, n):
    if n < 2:
        return False
    rev = a[:n][::-1].copy()
    z = zfunc(rev)
    for l in range(1, n // 2 + 1):
        if z[l] >= l:
            return True
    return False


def blocks(m, U):
    """Return (A, beta, glue) with A = B^(m)_U as int64 array, beta[t] = |B_t|, glue[t] = S_t."""
    B = np.array([m], dtype=np.int64)
    beta = {1: 1}
    glue = {}
    for t in range(1, U):
        arr = np.concatenate([B] * (m + 1))
        S = []
        while True:
            c = max(m, curling(arr, len(arr)))
            if c == m:
                break
            S.append(c)
            arr = np.append(arr, c)
        glue[t] = S
        B = arr
        beta[t + 1] = len(B)
    return B, beta, glue


def brute(m, N):
    a = np.zeros(N, dtype=np.int64)
    a[0] = m
    for n in range(1, N):
        a[n] = max(m, curling(a, n))
    return a


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "selfcheck"
    if cmd == "selfcheck":
        for m in (1, 2, 3):
            B, beta, glue = blocks(m, 8)
            print(m, [beta[t] for t in range(1, 9)])
            br = brute(m, len(B))
            assert (br == B).all(), m
        print("blocks agree with brute force")


@njit(cache=True)
def count_low(A, ends, m):
    """For each candidate prefix length in ends, 1 if curling(A[:p]) <= m else 0."""
    out = np.zeros(len(ends), dtype=np.int64)
    for i in range(len(ends)):
        out[i] = 1 if curling(A, ends[i]) <= m else 0
    return out


def candidates(beta, u, m):
    """Prefix lengths of (B_{u-1})^{a_{u-1}}...(B_1)^{a_1}, a_i in {0..m}  (van de Pol Lemma 16a)."""
    import itertools
    res = []
    for a in itertools.product(range(m + 1), repeat=u - 1):  # a[0] = a_{u-1}, ..., a[-1] = a_1
        p = sum(a[k] * beta[u - 1 - k] for k in range(u - 1))
        res.append((a, p))
    return res


def count(m, u):
    """#proper prefixes P of B^(m+1)_u with C(P) <= m; then t(m,n) = count(m, t(m+1,n)) + 1."""
    B, beta, _ = blocks(m + 1, u)
    cands = candidates(beta, u, m)
    ends = np.array([p for _, p in cands], dtype=np.int64)
    ok = count_low(B, ends, m)
    return int(ok.sum()), [(a, int(o)) for (a, _), o in zip(cands, ok)]


if __name__ == "__main__" and sys.argv[1:2] == ["count"]:
    m = int(sys.argv[2])
    for u in range(2, int(sys.argv[3]) + 1):
        c, _ = count(m, u)
        print(m, u, c, c / ((m + 1) ** (u - 1)), flush=True)


@njit(cache=True)
def min_square_suffix(a, n):
    """Smallest l with a[:n] ending in a square of half-length l, or 0."""
    if n < 2:
        return 0
    rev = a[:n][::-1].copy()
    z = zfunc(rev)
    for l in range(1, n // 2 + 1):
        if z[l] >= l:
            return l
    return 0


if __name__ == "__main__" and sys.argv[1:2] == ["defects"]:
    # For each u: list good Q (prefix of B_u, C<=1) such that B_u Q is bad, with the square found.
    U = int(sys.argv[2])
    B, beta, glue = blocks(2, U)
    print("beta2", [beta[t] for t in range(1, U + 1)])
    print("glue2", {t: "".join(map(str, glue[t])) for t in glue})
    for u in range(1, U):
        cands = candidates(beta, u, 1) if u >= 2 else [((), 0)]
        bad = []
        for a, p in cands:
            if min_square_suffix(B, p) == 0:  # Q good
                l = min_square_suffix(B, beta[u] + p)
                if l:
                    bad.append(("".join(map(str, a)), p, l))
        print(u, "d=", len(bad), bad, flush=True)


HMOD = 2147483647  # 2^31-1: products fit in int64; hash hits are re-verified directly


@njit(cache=True)
def _mulmod(a, b):
    return (a * b) % 2147483647


def glue_from_next(m, length_needed):
    """Glue strings S^(m)_t read off A^(m+1): segment A^(m+1) at prefixes with C <= m."""
    U = 2
    while True:
        B, beta, _ = blocks(m + 1, U)
        if len(B) >= length_needed:
            break
        U += 1
    cuts = [p for p in range(len(B) + 1) if curling(B, p) <= m]
    segs = ["".join(map(str, B[cuts[i]:cuts[i + 1]])) for i in range(len(cuts) - 1)]
    return segs, cuts


if __name__ == "__main__" and sys.argv[1:2] == ["glue"]:
    m = int(sys.argv[2])
    L = int(sys.argv[3])
    segs, cuts = glue_from_next(m, L)
    for i, s in enumerate(segs):
        if cuts[i + 1] > L:
            break
        print(i + 1, cuts[i], s)


@njit(cache=True)
def prefix_hash(a, base):
    n = len(a)
    H = np.zeros(n + 1, dtype=np.int64)
    P = np.ones(n + 1, dtype=np.int64)
    MODn = 2147483647
    for i in range(n):
        H[i + 1] = (_mulmod(H[i], base) + a[i]) % MODn
        P[i + 1] = _mulmod(P[i], base)
    return H, P


@njit(cache=True)
def _sub(H, P, i, j):
    MODn = 2147483647
    return (H[j] - _mulmod(H[i], P[j - i])) % MODn


@njit(cache=True)
def square_suffix_min(a, H, P, n, lmin):
    """Smallest half-length l >= lmin such that a[:n] ends in a square of half l; 0 if none."""
    for l in range(lmin, n // 2 + 1):
        if _sub(H, P, n - 2 * l, n - l) == _sub(H, P, n - l, n):
            ok = True
            for k in range(l):
                if a[n - 2 * l + k] != a[n - l + k]:
                    ok = False
                    break
            if ok:
                return l
    return 0


if __name__ == "__main__" and sys.argv[1:2] == ["defects2"]:
    U = int(sys.argv[2])
    B, beta, glue = blocks(2, U)
    H, P = prefix_hash(B, 1000003)
    good = [0]  # prefix lengths of good Q at current level (prefixes of B_u), starts with u=1: {eps}
    N = {1: 1}
    for u in range(1, U):
        new = []
        bad = []
        for q in good:
            n = beta[u] + q
            l = square_suffix_min(B, H, P, n, (q // 2) + 1)
            if l == 0:
                new.append(n)
            else:
                bad.append((q, l))
        good = good + new
        N[u + 1] = len(good)
        print(u, "N(u+1)=", len(good), "d=", len(bad), bad, flush=True)


@njit(cache=True)
def power_suffix_min(a, H, P, n, k, lmin):
    """Smallest block length l >= lmin such that a[:n] ends in a k-th power of a length-l block; 0 if none."""
    for l in range(lmin, n // k + 1):
        h = _sub(H, P, n - l, n)
        ok = True
        for i in range(1, k):
            if _sub(H, P, n - (i + 1) * l, n - i * l) != h:
                ok = False
                break
        if ok:
            for i in range(1, k):
                for t in range(l):
                    if a[n - (i + 1) * l + t] != a[n - l + t]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return l
    return 0


def tern_b(x, b, width):
    s = ""
    for _ in range(width):
        s = str(x % b) + s
        x //= b
    return s


if __name__ == "__main__" and sys.argv[1:2] == ["defects_m"]:
    # Level m: prefixes of B^(m+1)_u with C <= m.  Good recursion over B_u^a Q, a in 0..m.
    m, U = int(sys.argv[2]), int(sys.argv[3])
    k = m + 1
    B, beta, glue = blocks(m + 1, U)
    H, P = prefix_hash(B, 1000003)
    good = [0]
    for u in range(1, U):
        new, bad = [], []
        for a in range(1, m + 1):
            for q in good:
                n = a * beta[u] + q
                l = power_suffix_min(B, H, P, n, k, 1)
                if l == 0:
                    new.append(n)
                else:
                    # record Q's position in letters? print raw prefix length of Q and block length
                    bad.append((a, q, l))
        good = sorted(good + new)
        print(u, "N(u+1)=", len(good), "d=", len(bad), bad[:12], flush=True)
