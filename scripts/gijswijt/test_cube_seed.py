"""Run ./scripts/gijswijt/cube_seed.py test.  Tiny hand calculations anchor the probe."""
import json
import subprocess
import sys
from pathlib import Path

import pytest

from cube_seed import cube_witnesses, profile, support

# Opus's fixtures, also recorded in test_second_sep_sat.py.  Independent replay below
# checks the inferred shorter seed without sharing the production curl implementation.
Q5 = [
    "3332223222322322323332322332322232232322232223223232223222322322322332322232232322232223223232223222322322322332322232232322232223223232223222322323223",
    "2333232232222322232322223223223223222323223222322232322322232223232222322322232322322232223232232223222323222232232223232232223222323223222322232322323",
]


def slow_curl(w):
    return max([1] + [k for p in range(1, len(w) + 1)
                      for k in range(2, len(w) // p + 1) if w.endswith(w[-p:] * k)])


@pytest.mark.parametrize("word,n", list(zip(Q5, [135, 136])))
def test_saved_q5_words_have_shorter_seeds(word, n):
    assert len(word) == 151
    assert slow_curl(word[:n-1]) != int(word[n-1])
    assert all(slow_curl(word[:j]) == int(word[j]) for j in range(n, len(word)))
    rows = support(word, 5, 140, n)["supports"]
    assert rows[0]["context_free_overcurl_bound"] == 0
    assert rows[0]["third_copy_defects"][0]["repair_periods"] == ([42] if n == 135 else [40])
    assert rows[1]["forced_seed_lower_bound"] == 111
    assert (rows[1]["cube_start"], rows[1]["period"]) == ((21, 42) if n == 135 else (28, 40))


def test_constant_word_counts_and_direction():
    # Prefixes of 222222 have curls 1,2,3,4,5 at lengths 1..5.
    p = profile("22")
    assert p["exact_seed"] == 6
    assert p["context_free_overcurl_bound"] == 6
    assert p["third_copy_defects"] == [
        dict(index=0, bare=4, expected=2, contextual=4, kind="over", repair_periods=[], repair_starts=[]),
        dict(index=1, bare=5, expected=2, contextual=5, kind="over", repair_periods=[], repair_starts=[])]


def test_history_can_repair_an_undercurl():
    # 33 has curl 2, whereas 333 has curl 3: history supplies the missing 3.
    p = profile("3", "3")
    assert p["third_copy_defects"] == [
        dict(index=0, bare=2, expected=3, contextual=3, kind="under", repair_periods=[1], repair_starts=[0])]


def test_cube_witnesses_check_whole_blocks():
    assert cube_witnesses([2, 3] * 3) == [2]
    assert cube_witnesses([2, 3, 2, 3, 2, 2]) == []


def test_necklace_has_no_third_copy_defects():
    assert profile("2223")["third_copy_defects"] == []
    p = profile("222322232232223222323")
    assert p["third_copy_defects"] == []
    assert p["exact_seed"] == 11
    assert p["context_free_overcurl_bound"] == 0


def test_origin_undercurls_need_seed_without_any_overcurl():
    p = profile("33222322232223322")
    assert p["exact_seed"] == 36
    assert p["context_free_overcurl_bound"] == 0
    assert [(d["index"], d["kind"]) for d in p["third_copy_defects"]] == [(0, "under"), (1, "under")]


def test_reject_invented_orbit_and_pattern():
    with pytest.raises(ValueError, match="not generated"):
        support("32222322232223322322223222322233223222232223222332233", 4, 44, 1)
    with pytest.raises(ValueError, match="occurrence"):
        support("222222222", 4, 0, 9)


def test_real_cli_hand_control():
    run = subprocess.run([sys.executable, str(Path(__file__).with_name("cube_seed.py")),
                          "profile", "22"], check=True, capture_output=True, text=True)
    assert json.loads(run.stdout)["context_free_overcurl_bound"] == 6
