/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Chains
import LeanFormalizations.Combinatorics.Gijswijt.Seam

/-!
# The universal death funnel

Every CNC orbit (over `{2,3}`) with a tail of at least 100 dies through the same 123-letter word
`funnelU`.  This holds exhaustively for start lengths 12–22 (`scripts/gijswijt/universal2.py`), and for the
48-record (tail 131) and the 121-tail power starts.  Orbits with tails 60–99 end differently.

**It explains the top clump of Chaffin–Linderman–Sloane–Wilks** (arXiv:1212.6102, §4.1, Tables
11–12), where they write "we do not have a satisfactory model which explains this distribution".
A start `X ++ [3] ++ funnelU.take j` (`11 ≤ j`) regenerates the rest of `funnelU` and dies with
tail `123 − j`.  The `3` is forced (a `2` there always breaks the funnel), and `X` is free.  So
`t(n, i) = 2^(n − 124 + i)` for `101 ≤ i ≤ 112` while `|X| ≤ 14`.  This matches Table 11 at
`n = 22` exactly (`1, 1, 2, 4, …, 1024`), and its break at `i = 113` (count 17), since entry needs
`j ≥ 11`.  Rare interfering prefixes appear from `|X| = 15` (1, 2, 4, 8, 16, 32, 65 at
`|X| = 15..21`).  The `|X| = 20` count, `2^20 − 32 = 1048544`, is exactly CLSW's `t(32, 112)` in
Table 12 (`scripts/gijswijt/funnel2.py`).

The record mechanism is then: long life means entering the funnel early.  Ω(48) = 131 is 8 letters
of approach before the funnel.
-/

namespace LeanFormalizations.Gijswijt

/-- The universal 123-letter death funnel. -/
def funnelU : List ℕ :=
  [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,
   3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,
   3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3]

theorem funnelU_length : funnelU.length = 123 := by decide

/-- **The funnel regenerates itself** from any prefix of length `≥ 11`, and dies at its end. -/
theorem funnel_regenerates : ∀ j ∈ List.range' 11 113, lifeList 200 (funnelU.take j) = funnelU := by
  native_decide

/-- **Entry needs a `3`.**  For free prefixes `X` of length `1..8` (all of them), `X ++ funnelU.take 11`
runs the funnel iff `X` ends in `3`. -/
theorem funnel_entry_iff_three :
    ∀ f ∈ List.range' 1 8, ∀ c < 2 ^ f,
      let X := (bits f c).map (· + 2)
      (lifeList 200 (X ++ funnelU.take 11) = X ++ funnelU ↔ X.getLast? = some 3) := by
  native_decide

/-- Believed (`scripts/gijswijt/funnel2.py`): the entry law holds without exception for free
prefixes of length `≤ 15` (with the forced `3`, i.e. `|X| ≤ 14` before it). -/
theorem funnel_entry_iff_three_fifteen :
    ∀ f ∈ List.range' 1 15, ∀ c < 2 ^ f,
      let X := (bits f c).map (· + 2)
      (lifeList 200 (X ++ funnelU.take 11) = X ++ funnelU ↔ X.getLast? = some 3) := by
  sorry

/-- The 48-record (Ω(48) = 131) dies through the funnel. -/
theorem record48_funnel :
    funnelU.isSuffixOf (lifeList 200
      [2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3])
      = true := by
  native_decide

/-- Believed (`scripts/gijswijt/universal2.py`): every `{2,3}` start of length `12..22` with
tail `≥ 100` dies through the funnel. -/
theorem long_tails_funnel :
    ∀ n ∈ List.range' 12 11, ∀ c < 2 ^ n,
      let S := (bits n c).map (· + 2)
      100 + n ≤ (lifeList 200 S).length → funnelU.isSuffixOf (lifeList 200 S) = true := by
  sorry

/-- Believed (`scripts/gijswijt/ladder_search.py`): over **all** `{2,3}` starts of length
`≤ 28` with tail `≥ 40`, the anchor root depth (events past the start) is at most 3.  Not a cap for longer
starts: a 116-letter start reaches depth 4 (`rootDepth_counter114`, BoundedCubes.lean). -/
theorem allStarts_rootDepth_le_three :
    ∀ n ≤ 28, ∀ c < 2 ^ n,
      let l := lifeList 200 ((bits n c).map (· + 2))
      40 + n ≤ l.length → ∀ d < l.length, rootDepth l n d ≤ 3 := by
  sorry

/-- CLSW's conjectured records at `n = 68, 76, 77` (tails 132, 133, 173; arXiv:1212.6102, Table 3)
all die through the funnel.  The 173-tail orbit generates 50 letters before entering the funnel (`scripts/gijswijt/approach.py`). -/
theorem records_68_76_77_funnel :
    funnelU.isSuffixOf (lifeList 300
      [2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2])
      = true ∧
    funnelU.isSuffixOf (lifeList 300
      [2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3])
      = true ∧
    funnelU.isSuffixOf (lifeList 300
      [2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3])
      = true := by
  native_decide

/-- Believed (`scripts/gijswijt/hier.py`): the shared final stretch of long orbits is exactly
`3 :: funnelU` (124 letters), the forced `3` of the entry law included.  At `n = 24`, all 10489
orbits with tail `≥ 101` share it.  Tails `≥ 119` share 128 letters and tail 120 shares 142, so
there is no second funnel level. -/
theorem long_tails_funnel_three :
    ∀ c < 2 ^ 24,
      let S := (bits 24 c).map (· + 2)
      101 + 24 ≤ (lifeList 200 S).length → (3 :: funnelU).isSuffixOf (lifeList 200 S) = true := by
  sorry

/-! ## The funnel family and its triggers

Past the low clump, deaths go through exactly 14 funnels (`scripts/gijswijt/funnelset.py`).  Over all
starts of length 14..24 with tail `≥ 36`, the final 50 letters take exactly 14 values, and that
count is stable while the number of orbits grows 1000-fold.  The funnels are 64–74 letters long
(`scripts/gijswijt/funnels14.py`), and `funnelU` extends one of them (F01, tails 48–119).  Each regenerates
from a short *trigger*, 8–14 letters, usually with a forced preceding `3` (`scripts/gijswijt/triggers.py`).

**Triggers are not lethal in context** (`scripts/gijswijt/lethal.py`, all starts of length 16).  F02's
trigger `22322232`, preceded by `3`, appears 2789 times past the start, but only 10 of those
continue as the funnel; F04's trigger, 0 of 2796.  Only F01, F05 and F06 are lethal in the data.
Earlier history adds witnesses that override the local dynamics.  So "an immortal orbit must avoid
the triggers" is not a route. -/

/-- F02's trigger regenerates its funnel in isolation. -/
def trigF02 : List ℕ := [2,2,3,2,2,2,3,2]

/-- **Kill: triggers are not lethal in context.**  In the orbit of `2222222223222323`, F02's
trigger appears at position 24, preceded by a `3`, but the orbit then departs from the funnel. -/
theorem trigger_not_lethal :
    let l := lifeList 200 [2,2,2,2,2,2,2,2,2,3,2,2,2,3,2,3]
    (l.drop 24).take 8 = trigF02 ∧ l.getD 23 0 = 3 ∧ l.drop 24 ≠ lifeList 200 trigF02 := by
  native_decide

/-- Believed (`scripts/gijswijt/funnelset.py`, exhaustive for start lengths `14..24`): the
final 50 letters of `{2,3}` orbits with tail `≥ 36` take exactly 14 values. -/
theorem fourteen_death_windows :
    ∀ n ∈ List.range' 14 11,
      (((List.range (2 ^ n)).map (fun c => lifeList 400 ((bits n c).map (· + 2)))).filter
        (fun l => 36 + n ≤ l.length) |>.map (fun l => l.drop (l.length - 50))).dedup.length = 14 := by
  sorry

/-- The fourteen death windows: the final 50 letters of the funnel words F00–F13
(`scripts/gijswijt/funnels.json`). -/
def deathWindows : List (List ℕ) := [
    [2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,3,2],
    [2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3],
    [2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,3,2],
    [2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,3,2],
    [2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,3,2],
    [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,2,2,3,3,2],
    [3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,3,2,2,2,3],
    [2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,3,3,2],
    [2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,3,2],
    [2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,3,2],
    [2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,3,2,2,2,3,3,2],
    [2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,3,2],
    [2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,3,2],
    [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,3]]

/-- The windows are the n = 14 enumeration: every `{2,3}` start of length 14 with tail `≥ 36`
ends in one of them, and all fourteen occur. -/
theorem deathWindows_fourteen :
    let ends := (((List.range (2 ^ 14)).map (fun c => lifeList 400 ((bits 14 c).map (· + 2)))).filter
        (fun l => 36 + 14 ≤ l.length)).map (fun l => l.drop (l.length - 50))
    deathWindows.length = 14 ∧ (∀ w ∈ ends, w ∈ deathWindows) ∧ ∀ w ∈ deathWindows, w ∈ ends := by
  native_decide

/-- Believed: **finitely many deaths.**  For every start length, the final 50
letters of a `{2,3}` orbit with tail `≥ 36` is one of the fourteen windows.  Data: exhaustive for
`n = 14..24` (`fourteen_death_windows`); `scripts/gijswijt/funnelset_stress.py`, 20,000 seeded random starts
at each of `n = 40, 60, 100, 150` (half uniform, half built as runs of 1–3 twos between single
threes): 4,286, 4,248, 4,300 and 4,301 orbits with tail `≥ 36`, every one inside the fourteen. -/
theorem deathWindows_all_lengths (S : List ℕ) (hS : ∀ x ∈ S, x = 2 ∨ x = 3) (N : ℕ)
    (hN : S.length + 36 ≤ (lifeList N S).length) (hdie : (lifeList N S).length < S.length + N) :
    (lifeList N S).drop ((lifeList N S).length - 50) ∈ deathWindows := by
  sorry

/-! ## Funnels are seeded, not built

- `scripts/gijswijt/seeded.py`, starts of length 20, tail `≥ 36`: of 14,000+ orbits, exactly one generates
  its whole funnel; every other one has 2–20 letters of its funnel word inside the start.
- `scripts/gijswijt/lethal_word.py`: for start lengths 12–24, U's opening `3·U[:10]` is never *generated*
  by an orbit.  Every top-clump orbit has it seeded.  Only the records (n = 48, 68, 76, 77) build
  it, after 8, 9, 10 and 50 generated letters.  An occurrence that overlaps the start is not
  reliably lethal: at n = 24, 731 starts have a non-lethal one.

So a long life is the start being a fragment of a funnel word, played out by the dynamics.  The
dynamics consumes structure the start supplies and almost never builds a funnel itself.  This is
the Goodstein shape, where the hereditary representation is a stock that only runs down.  The
potential we lack is a measure of that stock. -/

/-- Believed (`scripts/gijswijt/lethal_word.py`): for start lengths `≤ 24`, no orbit
generates U's opening `3·U[:10]` entirely past its start. -/
theorem funnel_opening_never_generated :
    ∀ n ≤ 24, ∀ c < 2 ^ n,
      let l := lifeList 200 ((bits n c).map (· + 2))
      ∀ p, n ≤ p → (l.drop p).take 11 ≠ (3 :: funnelU).take 11 := by
  sorry

/-- Generated letters of `l` (from index `n0`) that continue no top witness's run: `l[n]` differs
from `l[n - p]` for every maximal-power period `p` of `l.take n`. -/
def novelCount (l : List ℕ) (n0 : ℕ) : ℕ :=
  ((List.range' n0 (l.length - n0)).filter fun n =>
    !(witnessAnchors (l.take n)).any fun dp => l.getD n 0 == l.getD (n - dp.2) 0).length

/-- **Kill: funnels are not copy cascades.**  Regenerating `U` from its 12-letter seed `3·U[:11]`,
40 of the 112 generated letters are novel (they break every top run; mostly cube-completion `3`s).
The 48-record's tail is 34% novel.  So "a potential counting unconsumed seed material" fails in
its simple form: the dynamics really does create letters, it just never creates a funnel. -/
theorem funnel_novelty :
    novelCount (lifeList 200 ((3 :: funnelU).take 12)) 12 = 40 := by
  native_decide

/-- **Why the entry law is exact up to 15 letters.**  The first interfering prefix
`X = 3232223223232223` (16 letters, `scripts/gijswijt/interfere.py`) extends a period-9 run of U's opening
backwards into a cube: span 27, reaching exactly 16 letters into `X`.  So the first generated letter
is `3` where `U` has `2`.  Sixteen letters is the shortest extension that cubes an opening run, so
`|X| ≤ 15` cannot interfere.  The exception counts `1, 2, 4, …, 32` at `|X| = 16..21` are the free
letters ahead of this forced 16-letter block, and the 65 at `|X| = 22` is 64 plus one second
mechanism. -/
theorem funnel_interference_cube :
    let X := [3,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3]
    let l := lifeList 200 (X ++ funnelU.take 11)
    l.getD (16 + 11) 0 = 3 ∧ funnelU.getD 11 0 = 2 ∧
      (l.take 27).drop 0 ≠ [] ∧
      (l.take (16 + 11)).drop (16 + 11 - 27) =
        (List.replicate 3 ((l.take (16 + 11)).drop (16 + 11 - 9))).flatten := by
  native_decide

/-! ## The funnel entry theorem

Let `V = 3 :: funnelU`.  By the seam lemma, a prefix `X` changes the orbit of `X ++ V.take 12` only
at a step `L` where a seam-crossing power has exponent above `V`'s own next letter.  By
`seam_witness`, that power's period `q` makes `V.take L` `q`-periodic.
- **`q < L`.**  `X` must end with the backward periodic continuation of `V.take L`, of length
  `c * q − L`.  Over all `(L, q)` this gives 34 minimal bad suffixes, `funnelBadSuffixes`
  (lengths 15–235).
- **`q ≥ L`.**  `X` must contain a copy of `V.take L ⊇ V.take 12` as a factor.

The theory predicts the brute-force interference counts `1, 2, 4, 8, 16, 32, 65` at `|X| = 15..21`
exactly, and agrees with the actual orbit on 19,725 of 19,725 random `X` of length 15–120
(`scripts/gijswijt/badpatterns.py`). -/

/-- The 34 minimal bad suffixes for entering the funnel through `3 :: funnelU.take 11`. -/
def funnelBadSuffixes : List (List ℕ) :=
  [[3,2,3,2,2,2,3,2,2,3,2,3,2,2,2],
   [3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2],
   [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2],
   [3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2],
   [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2],
   [2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2],
   [3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2],
   [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2],
   [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2],
   [3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2],
   [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2],
   [3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2],
   [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2],
   [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2],
   [3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2]]

/-! ### Proof of the funnel entry theorem -/

/-- Shifting the start of an orbit by its first generated letter. -/
theorem ext_append_curl (S : List ℕ) (t : ℕ) : ext (S ++ [curl S]) t = ext S (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ext, ih]; rfl

/-- `lifeList` runs `ext` while the curling number stays in `{2, 3}`. -/
theorem lifeList_eq_ext {S : List ℕ} {T f : ℕ} (hT : T ≤ f)
    (hgo : ∀ t < T, curl (ext S t) = 2 ∨ curl (ext S t) = 3)
    (hstop : curl (ext S T) = 1 ∨ 4 ≤ curl (ext S T)) : lifeList f S = ext S T := by
  induction T generalizing S f with
  | zero =>
    rcases f with _ | f
    · rfl
    · change curl S = 1 ∨ 4 ≤ curl S at hstop
      rw [lifeList]
      simp only [hstop, ↓reduceIte]
      rfl
  | succ T ih =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h0 := hgo 0 (by omega)
    have hns : ¬ (curl S = 1 ∨ 4 ≤ curl S) := by
      change curl S = 2 ∨ curl S = 3 at h0
      omega
    rw [lifeList]
    simp only [hns, ↓reduceIte]
    rw [ih (by omega)]
    · exact ext_append_curl S T
    · intro t ht
      rw [ext_append_curl]
      exact hgo (t + 1) (by omega)
    · rwa [ext_append_curl]

/-- `seam_witness` with the winning power exposed: `Y ^ curl (P ++ V) = A ++ V` with `A` a
suffix of `P`. -/
theorem seam_power {P V : List ℕ} (hV : V ≠ []) (h : curl V < curl (P ++ V)) :
    ∃ Y A : List ℕ, Y ≠ [] ∧ V.length < curl (P ++ V) * Y.length ∧ A <:+ P ∧
      (List.replicate (curl (P ++ V)) Y).flatten = A ++ V := by
  have hPV : P ++ V ≠ [] := by simp [hV]
  obtain ⟨Z, Y, hY, hZY⟩ := (curl_isGreatest hPV).1
  set k := curl (P ++ V) with hk
  set Yk := (List.replicate k Y).flatten with hYk
  have hYklen : Yk.length = k * Y.length := by simp [hYk]
  have hsufYk : Yk <:+ P ++ V := ⟨Z, hZY.symm⟩
  have hsufV : V <:+ P ++ V := List.suffix_append _ _
  have hlt : V.length < k * Y.length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    obtain ⟨A, hA⟩ := List.suffix_of_suffix_length_le hsufYk hsufV (by omega)
    have : k ≤ curl V := curl_ge ⟨A, Y, hY, hA.symm⟩
    omega
  obtain ⟨A, hA⟩ := List.suffix_of_suffix_length_le hsufV hsufYk (by omega)
  refine ⟨Y, A, hY, hlt, ⟨Z, ?_⟩, hA.symm⟩
  apply List.append_cancel_right (bs := V)
  rw [List.append_assoc, hA, hZY]

/-- **The finite check.**  For each step `L` of the funnel run and each short period `q < L`,
the minimal seam-crossing power of period `q` beating `curl (V.take L)` forces one of
`funnelBadSuffixes` as a suffix of the prefix. -/
theorem funnel_seam_check :
    ∀ L ∈ List.range' 12 113, ∀ q ∈ List.range' 1 (L - 1),
      ((3 :: funnelU).take L) <:+
          (List.replicate (max (curl ((3 :: funnelU).take L) + 1) (L / q + 1))
            (((3 :: funnelU).take L).drop (L - q))).flatten →
        ∃ p ∈ funnelBadSuffixes, p <:+
          ((List.replicate (max (curl ((3 :: funnelU).take L) + 1) (L / q + 1))
            (((3 :: funnelU).take L).drop (L - q))).flatten).take
            (max (curl ((3 :: funnelU).take L) + 1) (L / q + 1) * q - L) := by
  native_decide

/-- Under the entry hypotheses, the prefix never changes the curling number along the funnel. -/
theorem funnel_curl_eq (X : List ℕ)
    (hfac : ¬ ((3 :: funnelU).take 12) <:+: X)
    (hbad : ∀ p ∈ funnelBadSuffixes, ¬ p <:+ X) :
    ∀ L ∈ List.range' 12 113, curl (X ++ (3 :: funnelU).take L) = curl ((3 :: funnelU).take L) := by
  intro L hL
  have hL' := List.mem_range'_1.1 hL
  set W := (3 :: funnelU).take L with hW
  have hWlen : W.length = L := by
    rw [hW, List.length_take, List.length_cons, funnelU_length]; omega
  have hWne : W ≠ [] := by
    intro h; rw [h] at hWlen; simp at hWlen; omega
  by_contra hne
  have hlt : curl W < curl (X ++ W) :=
    lt_of_le_of_ne (curl_le_of_suffix (List.suffix_append _ _) hWne) (Ne.symm hne)
  obtain ⟨Y, A, hY, hkq, hAX, hYk⟩ := seam_power hWne hlt
  set k := curl (X ++ W) with hk
  set q := Y.length with hq
  have hqpos : 0 < q := List.length_pos_of_ne_nil hY
  have hk1 : 1 ≤ curl W := one_le_curl W
  have hAlen : A.length = k * q - L := by
    have := congrArg List.length hYk
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_append] at this
    rw [← hq] at this
    omega
  rcases Nat.lt_or_ge q L with hqL | hqL
  · -- short period: `Y` is the last `q` letters of `W`, and the prefix ends in a bad suffix
    set k0 := max (curl W + 1) (L / q + 1) with hk0
    have hk0k : k0 ≤ k := by
      have : L / q < k := (Nat.div_lt_iff_lt_mul hqpos).2 (by rw [← hWlen]; exact hkq)
      omega
    have hsplit : (List.replicate k Y).flatten =
        (List.replicate (k - k0) Y).flatten ++ (List.replicate k0 Y).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hk0k]
    have hYsuf : Y <:+ W := by
      have h1 : Y <:+ (List.replicate k Y).flatten := by
        obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [hm, List.replicate_succ', List.flatten_append]
        simp
      rw [hYk] at h1
      exact List.suffix_of_suffix_length_le h1 (List.suffix_append _ _) (by omega)
    have hYW : Y = W.drop (L - q) := by
      have := List.suffix_iff_eq_drop.1 hYsuf
      rw [hWlen] at this
      exact this
    have hk0len : ((List.replicate k0 Y).flatten).length = k0 * q := by simp [hq]
    have hk0L : L < k0 * q := by
      have := Nat.lt_succ_self (L / q)
      have h2 : L < (L / q + 1) * q := by
        have := Nat.lt_div_mul_add (a := L) hqpos
        nlinarith [Nat.div_add_mod L q, Nat.mod_lt L hqpos]
      calc L < (L / q + 1) * q := h2
        _ ≤ k0 * q := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hWsuf : W <:+ (List.replicate k0 Y).flatten := by
      have h1 : W <:+ (List.replicate k Y).flatten := by rw [hYk]; exact List.suffix_append _ _
      have h2 : (List.replicate k0 Y).flatten <:+ (List.replicate k Y).flatten := by
        rw [hsplit]; exact List.suffix_append _ _
      exact List.suffix_of_suffix_length_le h1 h2 (by omega)
    have hqmem : q ∈ List.range' 1 (L - 1) := List.mem_range'_1.2 ⟨hqpos, by omega⟩
    have hchk := funnel_seam_check L hL q hqmem
    rw [← hW, ← hYW, ← hk0] at hchk
    obtain ⟨p, hp, hpB⟩ := hchk hWsuf
    apply hbad p hp
    refine hpB.trans (List.IsSuffix.trans ?_ hAX)
    -- `B` is a suffix of `A`
    have hA : A = ((List.replicate k Y).flatten).take (k * q - L) := by
      rw [hYk, ← hAlen, List.take_left]
    have hlenR : ((List.replicate (k - k0) Y).flatten).length = (k - k0) * q := by simp [hq]
    have hkq' : k * q - L = (k - k0) * q + (k0 * q - L) := by
      have : k * q = (k - k0) * q + k0 * q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk0k]
      omega
    rw [hA, hsplit, hkq', ← hlenR, List.take_length_add_append]
    exact List.suffix_append _ _
  · -- long period: `W` is a factor of `A`, hence of `X`
    apply hfac
    have hk2 : 2 ≤ k := by omega
    obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hYk' : (List.replicate k Y).flatten = (List.replicate (m + 1) Y).flatten ++ Y := by
      rw [hm, List.replicate_succ' (n := m + 1), List.flatten_append]; simp
    have hWY : W <:+ Y := by
      have h1 : W <:+ (List.replicate k Y).flatten := by rw [hYk]; exact List.suffix_append _ _
      have h2 : Y <:+ (List.replicate k Y).flatten := by rw [hYk']; exact List.suffix_append _ _
      exact List.suffix_of_suffix_length_le h1 h2 (by omega)
    have hYR : Y <:+ (List.replicate (m + 1) Y).flatten := by
      rw [List.replicate_succ', List.flatten_append]; simp
    have hRA : (List.replicate (m + 1) Y).flatten <+: A := by
      have h1 : (List.replicate (m + 1) Y).flatten <+: (List.replicate k Y).flatten := by
        rw [hYk']; exact List.prefix_append _ _
      have h2 : A <+: (List.replicate k Y).flatten := by rw [hYk]; exact List.prefix_append _ _
      have hlen : ((List.replicate (m + 1) Y).flatten).length = (m + 1) * q := by simp [hq]
      refine List.prefix_of_prefix_length_le h1 h2 ?_
      rw [hlen, hAlen, hm]
      have : (m + 2) * q = (m + 1) * q + q := by ring
      omega
    have h12 : (3 :: funnelU).take 12 <+: W := by
      rw [hW]
      have : (3 :: funnelU).take 12 = ((3 :: funnelU).take L).take 12 := by
        rw [List.take_take]; congr 1; omega
      rw [this]; exact List.take_prefix _ _
    exact h12.isInfix.trans (hWY.isInfix.trans (hYR.isInfix.trans (hRA.isInfix.trans hAX.isInfix)))

/-- The funnel runs from its 12-letter opening, one letter per step. -/
theorem funnel_ext_take : ∀ t < 113, ext ((3 :: funnelU).take 12) t = (3 :: funnelU).take (12 + t) := by
  native_decide

/-- Along the funnel the curling number stays in `{2, 3}`. -/
theorem funnel_curl_two_three :
    ∀ t < 112, curl ((3 :: funnelU).take (12 + t)) = 2 ∨ curl ((3 :: funnelU).take (12 + t)) = 3 := by
  native_decide

/-- The funnel dies at its end. -/
theorem funnel_curl_end : curl ((3 :: funnelU).take 124) = 1 := by
  native_decide

/-- **Funnel entry theorem** (believed; proof route: `ext_append_of_curl_eq`,
`seam_witness`, and a finite check over `(L, q)`).  If `X` over `{2,3}` does not contain the
funnel's 12-letter opening and ends in no bad suffix, then `X ++ 3 :: funnelU.take 11` runs the
whole funnel and dies. -/
theorem funnel_entry_theorem (X : List ℕ) (hX : ∀ x ∈ X, x = 2 ∨ x = 3)
    (hfac : ¬ ((3 :: funnelU).take 12) <:+: X)
    (hbad : ∀ p ∈ funnelBadSuffixes, ¬ p <:+ X) :
    lifeList 300 (X ++ (3 :: funnelU).take 12) = X ++ 3 :: funnelU := by
  have heq := funnel_curl_eq X hfac hbad
  have hseam : ∀ t ≤ 112, ext (X ++ (3 :: funnelU).take 12) t = X ++ (3 :: funnelU).take (12 + t) := by
    intro t ht
    rw [ext_append_of_curl_eq (T := 112) ?_ t ht, funnel_ext_take t (by omega)]
    intro s hs
    rw [funnel_ext_take s (by omega)]
    exact heq (12 + s) (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hV : (3 :: funnelU).take 124 = 3 :: funnelU := by
    rw [List.take_of_length_le]; simp [funnelU_length]
  rw [lifeList_eq_ext (T := 112) (by omega), hseam 112 le_rfl, hV]
  · intro t ht
    rw [hseam t (by omega), heq (12 + t) (List.mem_range'_1.2 ⟨by omega, by omega⟩)]
    exact funnel_curl_two_three t ht
  · left
    rw [hseam 112 le_rfl, heq 124 (List.mem_range'_1.2 ⟨by omega, by omega⟩)]
    exact funnel_curl_end

/-- The first bad suffix is the interfering prefix of `funnel_interference_cube`. -/
theorem funnelBadSuffixes_head : funnelBadSuffixes.head? = some [3,2,3,2,2,2,3,2,2,3,2,3,2,2,2] := by
  decide

end LeanFormalizations.Gijswijt
