/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Dist

/-!
# The Gilbreath array and the antidiagonal chain

Row `0` is the input `a : ℕ → ℕ`; row `i + 1` is the absolute difference of adjacent entries of
row `i`.  The left diagonal is `diag a i = row a i 0`.

Main elementary facts (all proved, no `sorry`):

* `row_succ_le` : one step of the triangle inequality,
  `row a k (j + 1) ≤ row a (k + 1) j + row a k j`.
* `row_le_diag_add_sum` : iterating it down an antidiagonal.
* `self_le_diag_add_antidiag` : `a (n + 1) ≤ diag a (n + 1) + antidiag a n`, i.e.
  `d (n + 1) ≥ a (n + 1) - S n` where `S n` is the sum of antidiagonal `n`
  (the entries `row a i (n - i)`, `i ≤ n`).  A spike `a (n + 1)` travels down antidiagonal
  `n + 1` and can lose at most the neighbouring antidiagonal's sum on the way to the diagonal.
* `antidiag_congr` : `S n` depends only on `a 0, …, a n`, so for independent inputs it is
  independent of `a (n + 1)`.
* `row_le_of_le` : entries never exceed a bound on the top row.
* `antidiag_singleSpike` : a lone terminal spike of height `A` is copied into every entry of
  its arrival antidiagonal, so that antidiagonal has sum `(n + 1) * A`.  This exact control
  shows why an unconditional upper bound on `S n` must account for paths that already escape.
-/

namespace LeanFormalizations.Gilbreath

open Finset

/-- The Gilbreath array of `a`: `row a 0 j = a j` and
`row a (i + 1) j = |row a i j - row a i (j + 1)|` (natural-number distance). -/
def row (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => a j
  | i + 1, j => Nat.dist (row a i j) (row a i (j + 1))

/-- The left diagonal of the Gilbreath array. -/
def diag (a : ℕ → ℕ) (i : ℕ) : ℕ := row a i 0

/-- Sum of antidiagonal `n`: the entries `row a i (n - i)` for `i ≤ n`, running from
`a n` (row `0`) down to `diag a n` (row `n`). -/
def antidiag (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), row a i (n - i)

@[simp] theorem row_zero (a : ℕ → ℕ) (j : ℕ) : row a 0 j = a j := rfl

theorem row_succ (a : ℕ → ℕ) (i j : ℕ) :
    row a (i + 1) j = Nat.dist (row a i j) (row a i (j + 1)) := rfl

/-- The first difference row of an input sequence. -/
def firstDiff (a : ℕ → ℕ) (j : ℕ) : ℕ := Nat.dist (a j) (a (j + 1))

/-- Starting from the first difference row removes one level from the Gilbreath array. -/
theorem row_firstDiff (a : ℕ → ℕ) (i j : ℕ) :
    row (firstDiff a) i j = row a (i + 1) j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
      rw [row_succ, row_succ, ih, ih]

/-- The diagonal of the first difference row is the tail of the original diagonal. -/
theorem diag_firstDiff (a : ℕ → ℕ) (i : ℕ) :
    diag (firstDiff a) i = diag a (i + 1) := by
  exact row_firstDiff a i 0

/-- One step of the triangle inequality: `|x - y| ≥ y - x`. -/
theorem row_succ_le (a : ℕ → ℕ) (k j : ℕ) :
    row a k (j + 1) ≤ row a (k + 1) j + row a k j := by
  rw [row_succ, Nat.dist]
  omega

/-- The antidiagonal chain: walking from `row a k t` down-left to the diagonal. -/
theorem row_le_diag_add_sum (a : ℕ → ℕ) : ∀ t k : ℕ,
    row a k t ≤ row a (k + t) 0 + ∑ i ∈ range t, row a (k + i) (t - 1 - i)
  | 0, k => by simp
  | t + 1, k => by
    have h1 := row_succ_le a k t
    have h2 := row_le_diag_add_sum a t (k + 1)
    rw [sum_range_succ']
    have h3 : ∑ i ∈ range t, row a (k + (i + 1)) (t + 1 - 1 - (i + 1))
        = ∑ i ∈ range t, row a (k + 1 + i) (t - 1 - i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show k + (i + 1) = k + 1 + i by omega, show t + 1 - 1 - (i + 1) = t - 1 - i by omega]
    have h5 : row a (k + 0) (t + 1 - 1 - 0) = row a k t := by simp
    rw [h3, h5, show k + (t + 1) = k + 1 + t by omega]
    omega

/-- **Spike bound.**  `d (n + 1) ≥ a (n + 1) - S n`, with `S n = antidiag a n`. -/
theorem self_le_diag_add_antidiag (a : ℕ → ℕ) (n : ℕ) :
    a (n + 1) ≤ diag a (n + 1) + antidiag a n := by
  have h := row_le_diag_add_sum a (n + 1) 0
  have hs : ∑ i ∈ range (n + 1), row a (0 + i) (n + 1 - 1 - i)
      = ∑ i ∈ range (n + 1), row a i (n - i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.zero_add, Nat.add_sub_cancel]
  rw [hs, Nat.zero_add, row_zero] at h
  exact h

/-- `row a i j` depends only on `a j, …, a (j + i)`. -/
theorem row_congr (a b : ℕ → ℕ) : ∀ i j : ℕ,
    (∀ l, j ≤ l → l ≤ j + i → a l = b l) → row a i j = row b i j
  | 0, j, h => by simpa using h j le_rfl (by omega)
  | i + 1, j, h => by
    rw [row_succ, row_succ,
      row_congr a b i j fun l hl hl' => h l hl (by omega),
      row_congr a b i (j + 1) fun l hl hl' => h l (by omega) (by omega)]

/-- Shifting the input translates the columns of the difference array. -/
theorem row_shift_input (a : ℕ → ℕ) (j n k : ℕ) :
    row (fun i ↦ a (j + i)) n k = row a n (j + k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [row_succ, ih, Nat.add_assoc]

/-- The antidiagonal sum `S n` depends only on `a 0, …, a n`. -/
theorem antidiag_congr (a b : ℕ → ℕ) (n : ℕ) (h : ∀ l, l ≤ n → a l = b l) :
    antidiag a n = antidiag b n := by
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < n + 1 := mem_range.mp hi
  exact row_congr a b i (n - i) fun l _ hl => h l (by omega)

/-- Entries of the Gilbreath array never exceed a bound on the top row. -/
theorem row_le_of_le (a : ℕ → ℕ) (M : ℕ) (h : ∀ l, a l ≤ M) : ∀ i j, row a i j ≤ M
  | 0, j => h j
  | i + 1, j => by
    have h1 := row_le_of_le a M h i j
    have h2 := row_le_of_le a M h i (j + 1)
    rw [row_succ, Nat.dist]
    omega

/-! ### Exact single-spike arrival -/

/-- A single spike of height `A` at column `n`, with zero background. -/
def singleSpike (n A : ℕ) (j : ℕ) : ℕ := if j = n then A else 0

@[simp] theorem row_zero_input (i j : ℕ) : row (fun _ : ℕ ↦ 0) i j = 0 := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => simp only [row_succ, ih, Nat.dist_self]

/-- Before the cone of a single spike reaches column `n`, its row entries vanish. -/
theorem row_singleSpike_of_lt (n A i j : ℕ) (h : j + i < n) :
    row (singleSpike n A) i j = 0 := by
  rw [row_congr (singleSpike n A) (fun _ : ℕ ↦ 0) i j]
  · exact row_zero_input i j
  · intro l _ hl
    have hln : l < n := lt_of_le_of_lt hl h
    simp [singleSpike, Nat.ne_of_lt hln]

/-- The right edge of the spike's difference cone keeps its full height. -/
theorem row_singleSpike_rightEdge (n A i : ℕ) (hi : i ≤ n) :
    row (singleSpike n A) i (n - i) = A := by
  induction i with
  | zero => simp [singleSpike]
  | succ i ih =>
      have hi' : i ≤ n := by omega
      rw [row_succ,
        show n - (i + 1) + 1 = n - i by omega,
        ih hi', row_singleSpike_of_lt n A i (n - (i + 1)) (by omega),
        Nat.dist_zero_left]

/-- A terminal single spike reaches the left diagonal unchanged. -/
theorem diag_singleSpike (n A : ℕ) : diag (singleSpike n A) n = A := by
  simpa [diag] using row_singleSpike_rightEdge n A n le_rfl

/-- **Exact arrival control.**  Every entry on antidiagonal `n` of a terminal single spike is `A`,
so `S n = (n + 1) * A`.  In particular, large `S n` can be caused by a path on which the
diagonal has already escaped (when `2 ≤ A`); an unconditional reciprocal-`S` estimate does not
isolate the failure event of T1. -/
theorem antidiag_singleSpike (n A : ℕ) :
    antidiag (singleSpike n A) n = (n + 1) * A := by
  rw [antidiag]
  calc
    ∑ i ∈ range (n + 1), row (singleSpike n A) i (n - i) =
        ∑ _i ∈ range (n + 1), A := by
      refine sum_congr rfl fun i hi ↦ ?_
      exact row_singleSpike_rightEdge n A i (by
        have := mem_range.mp hi
        omega)
    _ = (n + 1) * A := by simp

/-! ### Sanity anchors (evaluated by the kernel, not `native_decide`) -/

/-- The primes `2, 3, 5, 7, 11, 13, 17, 19`: Gilbreath's diagonal reads `2, 1, 1, 1, …`. -/
private def primes8 (n : ℕ) : ℕ := [2, 3, 5, 7, 11, 13, 17, 19].getD n 0

example : (List.range 8).map (diag primes8) = [2, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel

/-- A spike of size `40` at column `6` over a `0,1` background. -/
private def spike (n : ℕ) : ℕ := if n = 6 then 40 else n % 2

/-- The spike bound is tight here: `a 6 = 40 = diag 6 + S 5 = 38 + 2`. -/
example : diag spike 6 = 38 ∧ antidiag spike 5 = 2 := by decide +kernel

end LeanFormalizations.Gilbreath
