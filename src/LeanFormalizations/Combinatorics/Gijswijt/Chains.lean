/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CNC

/-!
# Case B chains: anchor root depth

Case B of `immortal_shift_dichotomy` needs one anchor `d` at which infinitely many prefixes
`w[d:m]` are exact curling powers `Y^k`.  A root `Y` serves at most `k = 2, 3`, so Case B needs
unboundedly many distinct roots at one anchor: an unbounded *root depth*.

Data (`scripts/gijswijt/chaindepth.py`, `scripts/gijswijt/chaindepth_lossy.py`):
- **CNC power starts** (`Y ∈ {2,3}^m`, `m ≤ 22`, `k ∈ {2,3}`): root depth `≤ 3` everywhere (life `≤ 121`).
  Typical chains have periods `1 → 4 → 21` or `1 → 4 → 13`.
- **Control: the lossy-001 sibling.**  Root depth is 4, 4, 5 at lives 1194, 2007, 6833 (best starts of
  length 11, 16, 17), each anchored at the start/tail boundary.
- **Reading.**  Depth grows roughly like `log(life)`, and CNC's 3 at life ~120 sits on that curve.
  So bounded depth is a lifespan symptom, not evidence against Case B.  A geometric root ladder
  (periods growing about ×5 per level) is how the sibling buys long life.
-/

namespace LeanFormalizations.Gijswijt

/-- The orbit as a list, run until the curling number leaves `{2, 3}` (or the fuel runs out). -/
def lifeList : ℕ → List ℕ → List ℕ
  | 0, S => S
  | f + 1, S => if curl S = 1 ∨ 4 ≤ curl S then S else lifeList f (S ++ [curl S])

/-- The anchors `(d, p)` of the maximal witnesses of `l`: `l = X ++ Y ^ curl l`, `|Y| = p`,
`d = |X|`. -/
def witnessAnchors (l : List ℕ) : List (ℕ × ℕ) :=
  let c := curl l
  ((List.range (l.length / c)).map (· + 1)).filterMap fun p =>
    if l.drop (l.length - c * p) = (List.replicate c (l.drop (l.length - p))).flatten
    then some (l.length - c * p, p) else none

/-- Distinct witness periods anchored at `d`, over prefixes of `l` of length `≥ n0` with curling
number 2 or 3. -/
def rootDepth (l : List ℕ) (n0 d : ℕ) : ℕ :=
  (((List.range' n0 (l.length - n0)).filter fun m =>
      2 ≤ curl (l.take m) ∧ curl (l.take m) ≤ 3).flatMap fun m =>
    ((witnessAnchors (l.take m)).filter (·.1 = d)).map (·.2)).dedup.length

/-- Believed (`scripts/gijswijt/chaindepth.py`): every power-start orbit with `|Y| ≤ 22`
has root depth `≤ 3` at every anchor.  A small-start fact, not a cap: a 116-letter start reaches depth 4
(`rootDepth_counter114`). -/
theorem powerStart_rootDepth_le_three :
    ∀ m ≤ 22, ∀ c < 2 ^ m, ∀ k ∈ [2, 3],
      let l := lifeList 130 (List.replicate k ((bits m c).map (· + 2))).flatten
      ∀ d < l.length, rootDepth l (m * k) d ≤ 3 := by
  sorry

/-- A small instance, checked: the chain `1 → 4 → 21` at anchor 30 of the orbit of `(23222323223223)²`. -/
theorem rootDepth_example :
    rootDepth (lifeList 130 (List.replicate 2 [2,3,2,2,2,3,2,3,2,2,3,2,2,3]).flatten) 28 30 = 3 := by
  native_decide

/-! ## How CNC copies break

After an exact-square witness `w[a:a+2p] = Y²`, a third copy of `Y` either completes or breaks at
the first mismatch.  The break is *up* when the replayed letter exceeds the original (a repetition
longer than `p` appears), *down* when it falls short (the original leaned on context before the
anchor).  Tally over power-start orbits, `|Y| ≤ 12` (`scripts/gijswijt/breaks.py`):

| period | completes | up | down |
|---|---|---|---|
| `≤ 4` | 14694 | 6404 | 15291 |
| `5–12` | 54 | 1908 | 16551 |
| `≥ 13` | 447 | 6258 | 324 |

Long copies break upward, at 95%, and **every** such break (6258 of 6258,
`scripts/gijswijt/upbreaks.py`) is the period-`p` run itself reaching a cube.  The top witness has period
exactly `p`, and the orbit writes `3` where the original phase held `2`.  So long copies are
faithful up to the cube point, and the break *is* the run-counter rule (`e_p ≥ 2p ⇒ 3`).

**What the lossy sibling lacks.**  Its code writes the same letter for a square and a cube
(`2, 3 ↦ 0`), so a cube completion is not a deviation at all; only a fourth power is.  Its ladder
(`1 → 5 → 36 → 268 → 1712`) hides 2↔3 drift at two positions on each of its two lowest levels,
and replays its top two levels drift-free.  In CNC, every cube completion breaks the copy unless
that phase already holds a `3`.
-/


/-- First position `t < p` where the third copy of the last `p` letters disagrees, given the orbit
list `l` and the square's end `e`; `p` if the copy completes (or the list ends first). -/
def copyBreak (l : List ℕ) (e p : ℕ) : ℕ :=
  ((List.range p).find? fun t => e + t < l.length ∧ l.getD (e + t) 0 ≠ l.getD (e - p + t) 0).getD p

/-- An upward break at period `21`, checked: in the orbit of `(23222323223223)²`, the square
`w[30:72]` (root length 21) breaks its third copy with a replayed `3` over an original `2`. -/
theorem copyBreak_up_example :
    let l := lifeList 130 (List.replicate 2 [2,3,2,2,2,3,2,3,2,2,3,2,2,3]).flatten
    let t := copyBreak l 72 21
    t < 21 ∧ l.getD (72 + t) 0 = 3 ∧ l.getD (72 - 21 + t) 0 = 2 := by
  native_decide

/-- Believed (`scripts/gijswijt/upbreaks.py`, `|Y| ≤ 12`): when the third copy of a long
square root (`p ≥ 13`) breaks upward, the new top witness has period `p` and exponent 3.  The break
is the cube completion of the period-`p` run (6258 of 6258 cases). -/
theorem longUpBreak_isCube :
  ∀ m ≤ 12, ∀ c < 2 ^ m, ∀ k ∈ [2, 3],
    let l := lifeList 130 (List.replicate k ((bits m c).map (· + 2))).flatten
    ∀ e p, 13 ≤ p → 2 * p ≤ e → e ≤ l.length →
      curl (l.take e) = 2 → (l.take e).drop (e - p) = ((l.take e).drop (e - 2 * p)).take p →
      let t := copyBreak l e p
      t < p → e + t < l.length → l.getD (e - p + t) 0 < l.getD (e + t) 0 →
        (l.take (e + t)).drop (e + t - 3 * p) =
          (List.replicate 3 ((l.take (e + t)).drop (e + t - p))).flatten := by
  sorry

/-! ## Junction left-extensions: refuted as the ladder obstruction

Candidate mechanism: the second copy of a ladder root `Y_{i+1} = Y_i^k G` sees `G`'s tail where the
first copy saw the pre-anchor context, so a lower run's left extension could differ and shift its
cube point.  The lossy sibling refutes this as an obstruction (`scripts/gijswijt/junction.py`).  Its ladder
`1 → 5 → 36 → 268` (start `0100001010000101`, anchor 16) has equal left extensions in both copies at
every level: `(1: 0, 0)`, `(5: 2, 2)`, `(36: 9, 9)`.  Its hidden 2↔3 drift sits at the seam
(offsets 0–1 of copy 2 at level 5, offsets 5–6 at level 36), through witnesses that straddle it,
and is absent at levels 268 and 1712. -/

/-- How far the period-`p` run starting at `i` extends to the left. -/
def leftExt (l : List ℕ) (i p : ℕ) : ℕ :=
  ((List.range i).find? fun r => l.getD (i - 1 - r) 0 ≠ l.getD (i - 1 - r + p) 0).getD i

/-- The lossy-001 orbit as a list (`2, 3 ↦ 0`, `4 ↦ 1`), run while `curl ∈ [2, 4]`. -/
def lossyList : ℕ → List ℕ → List ℕ
  | 0, S => S
  | f + 1, S =>
    if 2 ≤ curl S ∧ curl S ≤ 4 then lossyList f (S ++ [if curl S = 4 then 1 else 0]) else S

/-- Believed (`scripts/gijswijt/junction.py`): in the lossy sibling's ladder, the junction
left extensions agree between copies at every level. -/
theorem lossy_junction_leftExt_agree :
    let l := lossyList 2100 [0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1]
    (leftExt l 16 1, leftExt l 16 5, leftExt l 16 36) = (0, 2, 9) ∧
    leftExt l (16 + 5) 1 = 0 ∧
    (leftExt l (16 + 36) 1, leftExt l (16 + 36) 5) = (0, 2) ∧
    (leftExt l (16 + 268) 1, leftExt l (16 + 268) 5, leftExt l (16 + 268) 36) = (0, 2, 9) := by
  sorry

/-- Believed (`scripts/gijswijt/ladder_death.py`): **the sibling's ladder dies of
faithfulness.**  From the length-17 start, the top root's period-1712 run, anchored at 17, replays
for 6831 letters (3.99 periods) before breaking at 6848, two steps before death by curl 1.  The run
reaches the fourth-power cap, whose letter breaks the copy, before a sixth level could form.  The
exponent cap racing the next level's formation is what bounds the ladder. -/
theorem lossy_ladder_dies_at_cap :
    let l := lossyList 7000 [0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1]
    l.length = 6850 ∧
      (∀ i, 17 ≤ i → i < 6848 - 1712 → l.getD i 0 = l.getD (i + 1712) 0) ∧
      l.getD 6848 0 ≠ l.getD (6848 - 1712) 0 := by
  sorry

end LeanFormalizations.Gijswijt
