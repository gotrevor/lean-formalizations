"""Persistent controls for scripts/gijswijt/c22_entry.py.

Run: ./scripts/gijswijt/c22_entry.py test   (or: uv run --with pytest --with numba --with numpy pytest scripts/gijswijt/test_c22_entry.py)
Known-answer control for `support_feasible` and for `after_two_root_witness_gt` (Support.lean): in
real alive orbits, every generated 3 that follows 2 Y'3Y' (Y' a 3-event root) is supported only by
cubes of period > q, and whenever one has period < 2q the run + context test must accept it.
"""
import subprocess
import sys
from pathlib import Path

import numpy as np

from c22_entry import curl, support_feasible


def orbit(start, steps):
    V = np.zeros(len(start) + steps, np.int64)
    V[:len(start)] = start
    n = len(start)
    while n < len(V):
        c = curl(V, n)
        V[n] = c
        n += 1
        if c == 1 or c >= 4:
            break
    return V[:n]


def cube_ends(V, e, r):  # V[:e] ends in a cube of period r
    return 3 * r <= e and all(V[t] == V[t - r] for t in range(e - 2 * r, e))


def occurrences(V, n0, q):
    """m with V[m-1] = 2, V[m:m+2q-1] = Y'3Y', V[m+2q-1] = 3 generated, Y' a 3-event root."""
    for m in range(n0 + 1, len(V) - 2 * q):
        if V[m - 1] != 2 or V[m + q - 1] != 3 or V[m + 2 * q - 1] != 3:
            continue
        if any(V[m + k] != V[m + q + k] for k in range(q - 1)):
            continue
        Y = list(V[m:m + q - 1])
        E = np.array(Y + [3] + Y + [3] + Y, np.int64)
        if curl(E, len(E)) != 2:
            continue
        yield m


def control_cases(seed=1, starts=400, qmax=8):
    rng = np.random.default_rng(seed)
    out = []
    for _ in range(starts):
        S = rng.integers(2, 4, size=int(rng.integers(8, 24)))
        V = orbit(S, 400)
        alive = len(V) if all(x in (2, 3) for x in V) else len(V) - 1
        V = V[:alive]
        for q in range(2, qmax + 1):
            for m in occurrences(V, len(S), q):
                rs = [r for r in range(1, (m + 2 * q - 1) // 3 + 1) if cube_ends(V, m + 2 * q - 1, r)]
                out.append((V, m, q, rs))
    return out


def test_controls_exist():
    cases = control_cases()
    assert sum(1 for _, _, q, rs in cases if any(q < r < 2 * q for r in rs)) >= 5


def test_support_period_exceeds_q():
    for V, m, q, rs in control_cases():
        assert rs and min(rs) > q, (m, q, rs)


def test_short_support_accepted():
    for V, m, q, rs in control_cases():
        if any(q < r < 2 * q for r in rs):
            X = np.ascontiguousarray(V[m - 1:])
            assert support_feasible(X, len(X), q, False)
            assert support_feasible(X, len(X), q, True)


def test_cli_counts():
    out = subprocess.run([sys.executable, str(Path(__file__).with_name("c22_entry.py")), "12", "run"],
                         check=True, capture_output=True, text=True, timeout=300).stdout
    assert "q=12: roots 1422, late survivors 152, no feasible short support: run 43, run+context 66" in out
