"""Persistent controls for the actual root-search CLI and its return matcher.

Run: ./scripts/gijswijt/rotten_reduced_roots.py test
The q=4 mirrored orbit is independently checked in Gijswijt/SeamDescent.lean.
"""
import subprocess
import sys
from pathlib import Path

import numpy as np

from rotten_reduced_roots import b_return


def cli(*args):
    return subprocess.run(
        [sys.executable, str(Path(__file__).with_name("rotten_reduced_roots.py")), *args],
        check=True, capture_output=True, text=True, timeout=60,
    ).stdout


def test_return_matcher_complete_copy_and_preceding_letter():
    # Prefix 23 occurs at offsets 0 and 3 in 23223; only offset 3 is a return.
    w = np.array([2, 3, 2, 2, 3], dtype=np.int64)
    assert b_return(w, 5, 2, 2) == 3
    assert b_return(w, 5, 2, 3) == -1
    assert b_return(w, 4, 2, 2) == -1  # incomplete copy must not count


def test_original_mirrored_power_control():
    out = cli("4", "4", "control")
    assert "roots with curl(Y'aY'aY')=2: 5" in out
    assert "later 3-power: 2" in out
    assert "Y'=223 M=41" in out
    assert "alive at cap 400: 0" in out


def test_mirrored_return_control():
    out = cli("4", "4", "control", "return")
    assert "Y'=223 offset=21" in out
    assert "alive at cap 400: 0" in out


def test_explicit_return_letter():
    assert "Y'=223 offset=21" in cli("4", "4", "control", "return", "after=3")
    out = cli("4", "4", "control", "return", "after=2")
    assert "return after 2: 1" in out
    assert "Y'=232 offset=11" in out


def test_death_and_cap_are_distinguished():
    # The single q=1 root gives E=33, then writes 2 and dies at 332.
    out = cli("1", "1", "return", "stats")
    assert "return after 2: 0" in out
    assert "alive at cap 400: 0" in out
    assert "max generated 2/3 tail: 1, tails >= 2q: 0" in out
    capped = cli("1", "1", "return", "cap=0")
    assert "alive at cap 0: 1" in capped
