/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CNC

/-!
# Sibling data for the CNC attack (2026-10-06)

Computational kills and observations that are not structure lemmas.
-/

namespace LeanFormalizations.Gijswijt

/-- Length of the longest suffix of `l` with period `b` (`b ≥ 1`). -/
def runLen (l : List ℕ) (b : ℕ) : ℕ :=
  let r := l.reverse
  min r.length
    (b + ((List.range (r.length - b)).takeWhile fun i => r.getD i 0 == r.getD (i + b) 0).length)

/-- Every suffix repetition of `l` has exponent `< 13/5` (so `< φ²`): the "tight" steps that
`immortal_tight_squares` forces infinitely often. -/
def Tight (l : List ℕ) : Prop := ∀ b ∈ List.range' 1 l.length, 5 * runLen l b < 13 * b

instance (l : List ℕ) : Decidable (Tight l) := by unfold Tight; infer_instance

/-- **Kill.**  A tight step is not a death sentence: start `22322232` is tight with curling
number 2 at step 0 and survives 56 further steps (it dies at step 57).  Over all length-16
starts, tight steps survive 20+ more steps 30% of the time against 25% for loose steps
(`scripts/gijswijt/tight.py`). -/
theorem tight_step_survives :
    curl (ext [2, 2, 3, 2, 2, 2, 3, 2] 0) = 2 ∧ Tight (ext [2, 2, 3, 2, 2, 2, 3, 2] 0) ∧
      ∀ j ≤ 56, curl (ext [2, 2, 3, 2, 2, 2, 3, 2] j) ≠ 1 := by
  native_decide

/-- The reset sibling: run CNC, but on death append `R` instead of stopping. -/
def resetStep (R : List ℕ) (l : List ℕ) : List ℕ :=
  let c := curl l
  if 2 ≤ c ∧ c ≤ 3 then l ++ [c] else l ++ R

/-- Computed by `scripts/gijswijt/reset.py`: with `S₀ = R` the length-48
Chaffin–Sloane record, the reset sibling's first gaps between resets are
`417, 61, 74, 61, 151, 61, 74, 61, 164, …`.  The record gap grows only slowly
(417, 487, 610 by length 80000) at a near-constant reset density of about 0.008, the same
hierarchical shape as the 1s of Gijswijt's sequence.  Recorded as the first two resets. -/
theorem reset_sibling_first_resets :
    let S := [2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,
      3,2,2,3,2,3]
    let o := fun k => (resetStep S)^[k] S
    (o 131).length = 179 ∧ ¬ (2 ≤ curl (o 131) ∧ curl (o 131) ≤ 3) := by
  native_decide

end LeanFormalizations.Gijswijt

namespace LeanFormalizations.Gijswijt

/-! ## A morphic witness for the square-ending threshold

`σ : a ↦ abca, b ↦ a, c ↦ c`, fixed point from `a`, coded `a ↦ 0001, b ↦ 001, c ↦ 01`
(found by `scripts/gijswijt/abc_morph.py`).  To length 6000 (`scripts/gijswijt/abc_verify.py`) every prefix of length
`≥ 15` ends in a square and the maximal exponent is exactly 3.  The morphism's growth rate is
`1 + √2` (Pell numeration), so Walnut could decide both properties outright. -/

/-- One application of `σ` (letters `0 = a, 1 = b, 2 = c`). -/
def sigmaABC (l : List ℕ) : List ℕ :=
  l.flatMap fun x => if x = 0 then [0, 1, 2, 0] else if x = 1 then [0] else [2]

/-- The coding `a ↦ 0001, b ↦ 001, c ↦ 01`. -/
def codeABC (l : List ℕ) : List ℕ :=
  l.flatMap fun x => if x = 0 then [0, 0, 0, 1] else if x = 1 then [0, 0, 1] else [0, 1]

/-- The first letters of the coded fixed point (`k` iterations). -/
def abcPrefix (k : ℕ) : List ℕ := codeABC (sigmaABC^[k] [0])

/-- Finite check: prefixes of lengths `15 … 300` all end in a square, and no suffix of any prefix
of length `≤ 300` has exponent above 3. -/
theorem abcPrefix_squareEnding_exponentThree :
    (abcPrefix 6).length ≥ 300 ∧
    (∀ n ∈ List.range' 15 286, 2 ≤ curl ((abcPrefix 6).take n)) ∧
    (∀ n ∈ List.range' 1 300, ∀ b ∈ List.range' 1 n, runLen ((abcPrefix 6).take n) b ≤ 3 * b) := by
  native_decide

/-- Believed: the coded fixed point is an infinite witness for
`squareEnding_exponentThree_exists`.  Evidence: checked to length 6000. -/
theorem abc_witness :
    ∀ n ≥ 15, 2 ≤ curl ((abcPrefix n).take n) ∧
      ∀ b ∈ List.range' 1 n, runLen ((abcPrefix n).take n) b ≤ 3 * b := by
  sorry

end LeanFormalizations.Gijswijt

namespace LeanFormalizations.Gijswijt

/-! ## Block renormalization does not close

Long tails factor into blocks `2^a 3` (`a ≤ 3`; `2222` is a fourth power).  At block level:
block-curl 1 is always followed by `a = 3` (27996/27996) and block-curl 3 by `a = 0`
(1399/1399, forced: a block cube is a letter cube), but block-curl 2 is not determined even
given the previous block, the block-witness period and the replayed block: key `(3, 1, 3)` is
followed by `a = 1` 11132 times, `a = 2` 12586 times, `a = 0` 184 times (`scripts/gijswijt/blockrenorm2.py`,
all length-18 starts with tail `≥ 40`).  Letter squares straddle block boundaries. -/

/-- The `{2,3}` word's blocks: lengths of the `2`-runs closed by each `3`. -/
def blockLens (l : List ℕ) : List ℕ :=
  ((l.splitOn 3).dropLast).map List.length

/-- The block-level key `(previous a = 3, block witness period 1, replayed a = 3, block-curl 2)`
does not determine the next block.  One orbit, start `22232232223222`, meets the key at steps 1
and 11; the next block has `a = 1` the first time and `a = 2` the second. -/
theorem block_renorm_not_closed :
    let S := [2,2,2,3,2,2,3,2,2,2,3,2,2,2]
    (∀ s ∈ [1, 11], (blockLens (ext S s)).reverse.take 2 = [3, 3] ∧
      curl (blockLens (ext S s)) = 2 ∧ (ext S s).getLast? = some 3) ∧
    blockLens (ext S 3) = blockLens (ext S 1) ++ [1] ∧
    blockLens (ext S 14) = blockLens (ext S 11) ++ [2] := by
  native_decide

end LeanFormalizations.Gijswijt
