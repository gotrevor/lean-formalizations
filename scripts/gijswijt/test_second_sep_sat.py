"""Persistent controls for scripts/gijswijt/second_sep_sat.py.

Run: uv run --with pytest --with python-sat --with numba --with numpy pytest scripts/gijswijt/test_second_sep_sat.py
"""
import subprocess
import sys
from pathlib import Path

import numpy as np

from second_sep_sat import scan, solve
from test_c22_entry import orbit

TIGHT44 = "32222322232223322322223222322233223222232223222332233"  # q = 4, Y' = 223, g = 44
LATE26 = "3223223322322322332232232233223"                         # q = 4, Y' = 322, g = 22
# q = 5, 140-letter starts, g = 140 (not minimal: they regenerate from 135 and 136 letters, and 110-letter starts already succeed)
Q5_140 = {
    "2322": "3332223222322322323332322332322232232322232223223232223222322322322332322232232322232223223232223222322322322332322232232322232223223232223222322323223",
    "2232": "2333232232222322232322223223223223222323223222322232322322232223232222322322232322322232223232232223222323222232232223232232223222323223222322232322323",
}

# q = 5, Y' = 2322: the shortest start found within the window, 102 letters, g = 107
# (start length 101 is UNSAT for g <= 161, so no start of length <= 101 succeeds at 101 <= g <= 161)
Q5_102 = "2323222322323222322232232322232223223223232223223232223222322323222322232232232322232232322232223223232223222322323223"


def cli(*args):
    return subprocess.run([sys.executable, str(Path(__file__).with_name("second_sep_sat.py")), *args],
                          check=True, capture_output=True, text=True, timeout=300).stdout


def test_scan_flags_tight_counterexample():
    V = orbit(np.array([int(c) for c in TIGHT44[:44]], np.int64), 40)
    assert "".join(map(str, V[:len(TIGHT44)])) == TIGHT44
    assert scan(V, len(V), 4, 8) == 44


def test_late_counterexample_replays():
    V = orbit(np.array([int(c) for c in LATE26[:26]], np.int64), 10)
    assert "".join(map(str, V[:len(LATE26)])) == LATE26
    assert "".join(map(str, V[22:31])) == "232233223"


def test_sat_finds_tight_counterexample():
    pat = [2, 2, 2, 3, 3, 2, 2, 3, 3]
    assert solve(44, 44, pat) is not None


def test_enum_calibration_and_q4():
    out = cli("enum", "3", "5")
    assert "q=3: starts 256, with 2Y'3Y'3 at g >= 2q: 3" in out
    assert "q=4: starts 2048, with 2Y'3Y'3 at g >= 2q: 0, alive at cap 2000: 0" in out
    assert "q=5: starts 16384, with 2Y'3Y'3 at g >= 2q: 0, alive at cap 2000: 0" in out


def test_short_sat_calibration():
    out = cli("3", "0", "12", "short")
    assert "q=3 Y'=22: SAT" in out


def test_q5_long_start_examples():
    """Fixtures for the q = 5 history threshold: replay, pattern at 140, support period 13 from 111."""
    for y, w in Q5_140.items():
        Y = [int(c) for c in y]
        V = orbit(np.array([int(c) for c in w[:140]], np.int64), 20)
        assert "".join(map(str, V[:len(w)])) == w
        assert [int(c) for c in w[140:151]] == [2] + Y + [3] + Y + [3]
        assert scan(V, len(V), 5, 10) == 140
        e = 150
        assert all(w[t] == w[t - 13] for t in range(e - 39 + 13, e)) and w[110] != w[123]


def test_q5_shortest_start():
    """102-letter start: replay, pattern at 107, final 3 supported by period 13 from 78, whose
    deficient 3 is repaired by period 38 from position 0 (same nesting as the 140 fixtures)."""
    w = Q5_102
    V = orbit(np.array([int(c) for c in w[:102]], np.int64), 20)
    assert "".join(map(str, V[:len(w)])) == w
    assert w[107:118] == "2" + "2322" + "3" + "2322" + "3"
    assert scan(V, len(V), 5, 10) == 107
    e = 117
    assert all(w[t] == w[t - 13] for t in range(78 + 13, e)) and w[77] != w[90]
    assert all(w[t] == w[t - 38] for t in range(38, 114))
