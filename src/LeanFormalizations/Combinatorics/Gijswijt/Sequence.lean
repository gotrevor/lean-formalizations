/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Curling

/-!
# Gijswijt's sequence and its higher-order relatives

`A⁽ᵐ⁾(1) = m`, `A⁽ᵐ⁾(n+1) = max m (curl (A⁽ᵐ⁾(1), …, A⁽ᵐ⁾(n)))`.  With `curl [] = 1` both clauses
are one recurrence.  `m = 1` is Gijswijt's sequence (OEIS A090822).  Positions are 0-indexed in
Lean: `term 1 0 = 1`.
-/

namespace LeanFormalizations.Gijswijt

/-- The first `n` terms of `A⁽ᵐ⁾`. -/
def prefixM (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => let l := prefixM m n; l ++ [max m (curl l)]

/-- The `i`-th term of `A⁽ᵐ⁾` (0-indexed). -/
def term (m i : ℕ) : ℕ := (prefixM m (i + 1)).getLast?.getD 0

/-- Gijswijt's sequence, 0-indexed. -/
abbrev A (i : ℕ) : ℕ := term 1 i

theorem prefixM_length (m n : ℕ) : (prefixM m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixM, ih]

/-- The opening of A090822. -/
theorem A_opening :
    (List.range 23).map A = [1, 1, 2, 1, 1, 2, 2, 2, 3, 1, 1, 2, 1, 1, 2, 2, 2, 3, 2, 1, 1, 2, 1] := by
  native_decide

/-- The first 3 is at (1-indexed) position 9. -/
theorem first_three : A 8 = 3 ∧ ∀ i < 8, A i ≠ 3 := by
  native_decide

/-- The first 4 is at (1-indexed) position 220 (OEIS A091409). -/
theorem first_four : A 219 = 4 ∧ ∀ i < 219, A i ≠ 4 := by
  native_decide

/-- Every term is positive. -/
theorem one_le_term (m i : ℕ) (hm : 1 ≤ m) : 1 ≤ term m i := by
  simp only [term, prefixM, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.getD_some]
  exact hm.trans (le_max_left _ _)

end LeanFormalizations.Gijswijt
