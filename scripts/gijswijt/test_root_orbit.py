"""Persistent controls for scripts/gijswijt/root_orbit.py.

Run: uv run --with pytest --with python-sat --with numba --with numpy pytest scripts/gijswijt/test_root_orbit.py
"""
import numpy as np

from root_orbit import run, sweep, two_event, word_at


def arr(s):
    return np.array([int(c) for c in s], np.int64)


def test_run_starts_with_event_word():
    # Y' = 3232 (q = 5): E = 3232 3 3232 3 3232
    V, end = run(arr("3232"), 50)
    assert "".join(map(str, V[:14])) == "32323323233232"
    assert end >= 14


def test_word_detector_teeth():
    Y = arr("223")
    V = arr("3" * 20 + "2" + "223" + "3" + "223" + "3" + "2")
    assert word_at(V, len(V), Y, 8) == 20
    assert word_at(V, len(V), Y, 21) == -1          # window start too late
    assert word_at(V, len(V), arr("322"), 8) == -1  # the SAME Y' is required
    W = V.copy(); W[27] = 2                           # break the second copy
    assert word_at(W, len(W), Y, 8) == -1


def test_two_event_on_real_orbit():
    # Y' = 3232: the orbit starts 32323, so 2 :: V[:5] = (23)^3, a 2-event of period 2 (by hand)
    V, end = run(arr("3232"), 50)
    assert two_event(V, end, 1) == 2
    assert two_event(V, end, 3) == -1 or two_event(V, end, 3) >= 3


def test_sweep_small_q():
    # roots per q (curl(Y'3Y'3Y') = 2): 5, 12, 20 for q = 4, 5, 6; no word, no event, all die
    for q, nroots in ((4, 5), (5, 12), (6, 20)):
        isroot, g, p, length, capped = sweep(q, 2000)
        R = isroot == 1
        assert int(R.sum()) == nroots
        assert (g[R] < 0).all() and (p[R] < 0).all() and not capped[R].any()
