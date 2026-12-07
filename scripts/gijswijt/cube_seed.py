#!/usr/bin/env -S uv run --quiet --with numba --with numpy --with pytest python3
"""Seed length of an exact cube.  For a root R in {2,3}^p, m0(R) is the least m such that the
orbit of R^3[:m] regenerates R^3, i.e. curl(R^3[:j]) = R^3[j] for all m <= j < 3p.  Then the
orbit of any start R^3[:m] with m0 <= m < 3p passes through the exact cube R^3 (an alive step,
letters 2/3).  Report min over R of m0(R)/p per p, the roots attaining it, and how many roots
have m0 < 1.5 p (the reduced configuration of CLSW Conjecture 22 needs a root 2Z' with
m0 < 1.5 p).

`profile R [H]`: exact defect positions in R^3, with optional preceding history H.
The last over-curl gives a seed lower bound valid under ANY preceding history.
Under-curls may instead be repaired by history.  JSON includes every defect in
the third copy, and cube witnesses for repairs of a deficient 3.
`support WORD Q G N`: inspect each cube supporting the final 3 of a 2Y3Y3
occurrence at G, checking that WORD[N:] is actually generated from WORD[:N].
`test`: persistent CLI and arithmetic controls in test_cube_seed.py.
"""
import json
import sys
from pathlib import Path
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full

@njit(parallel=True, cache=True)
def seeds(p):
    N = 1 << p
    out = np.zeros(N, np.int64)
    for code in prange(N):
        W = np.zeros(3 * p, np.int64)
        for i in range(p): W[i] = 2 + ((code >> (p - 1 - i)) & 1)
        for i in range(p, 3 * p): W[i] = W[i - p]
        m = 3 * p
        while m > 1 and curl_full(W, m - 1) == W[m - 1]: m -= 1
        out[code] = m
    return out


def curling(w):
    """Exact curling number; the empty prefix is never generated in this probe."""
    return int(curl_full(np.array(w, np.int64), len(w)))


def cube_witnesses(w):
    return [p for p in range(1, len(w) // 3 + 1)
            if w[-3*p:] == w[-p:] * 3]


def profile(root, history=""):
    if not root or any(c not in "23" for c in root + history):
        raise ValueError("R must be nonempty and R,H must use only 2 and 3")
    R, H = list(map(int, root)), list(map(int, history))
    W = R * 3
    defects = []
    exact_seed = 1
    over_bound = 0
    contextual_seed = max(1, len(H))
    for j, expected in enumerate(W):
        actual = curling(W[:j]) if j else 0
        contextual = curling(H + W[:j]) if H or j else 0
        if actual != expected:
            exact_seed = j + 1
        if j and actual > expected:
            over_bound = j + 1
        if contextual != expected:
            contextual_seed = len(H) + j + 1
        if j >= 2 * len(R) and actual != expected:
            repairs = cube_witnesses(H + W[:j]) if actual < expected == contextual == 3 else []
            defects.append(dict(index=j - 2 * len(R), bare=actual, expected=expected,
                                contextual=contextual, kind="over" if actual > expected else "under",
                                repair_periods=repairs,
                                repair_starts=[len(H) + j - 3 * p for p in repairs]))
    return dict(period=len(R), history_length=len(H), exact_seed=exact_seed,
                context_free_overcurl_bound=over_bound,
                contextual_seed=contextual_seed, third_copy_defects=defects)


def support(word, q, g, n):
    if q < 1 or g < 0 or not 1 <= n <= len(word) or any(c not in "23" for c in word):
        raise ValueError("invalid word, period, position or seed length")
    V = list(map(int, word))
    end = g + 2 * q
    if end >= len(V):
        raise ValueError("word does not contain the second separator")
    Y = V[g + 1:g + q]
    if V[g:end + 1] != [2] + Y + [3] + Y + [3] or curling(Y + [3] + Y + [3] + Y) > 2:
        raise ValueError("not a root-conditioned 2Y3Y3 occurrence")
    if any(curling(V[:j]) != V[j] for j in range(n, len(V))):
        raise ValueError("word suffix is not generated from the claimed start")
    rows = []
    pending = [(end - 3 * r, r) for r in cube_witnesses(V[:end])]
    seen = set()
    while pending:
        a, r = pending.pop(0)
        if (a, r) in seen:
            continue
        seen.add((a, r))
        row = profile(word[a:a+r], word[:a])
        row.update(cube_start=a, root=word[a:a+r],
                   supports_final_separator=(a + 3 * r == end),
                   forced_seed_lower_bound=a + row["context_free_overcurl_bound"]
                   if row["context_free_overcurl_bound"] else 0)
        rows.append(row)
        for defect in row["third_copy_defects"]:
            pending.extend(zip(defect["repair_starts"], defect["repair_periods"]))
    return dict(q=q, pattern_start=g, seed_length=n, supports=rows)

if __name__ == "__main__":
    if sys.argv[1] == "test":
        import pytest
        raise SystemExit(pytest.main([str(Path(__file__).with_name("test_cube_seed.py")), "-q"]))
    if sys.argv[1] == "profile":
        print(json.dumps(profile(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else "")))
        raise SystemExit(0)
    if sys.argv[1] == "support":
        print(json.dumps(support(sys.argv[2], *map(int, sys.argv[3:6]))))
        raise SystemExit(0)
    for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        m = seeds(p)
        best = int(m.min())
        args = np.nonzero(m == best)[0]
        f = lambda c: ''.join(str(2 + ((int(c) >> (p - 1 - i)) & 1)) for i in range(p))
        low = int((2 * m < 3 * p).sum())
        low2 = int(((2 * m < 3 * p) & (np.arange(len(m)) >> (p - 1) == 0)).sum())
        print(f"p={p}: min m0={best} (m0/p={best/p:.2f}) e.g. {f(args[0])}; roots with m0 < 1.5p: {low} (starting with 2: {low2})", flush=True)
