/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CNC

/-!
# Alphabet reduction: an immortal start must contain both 2 and 3

* `immortal_two_mem` (given Mignosi–Restivo–Salemi): an immortal orbit appends `2` infinitely
  often (`immortal_tight_squares`) and only appends start letters (`immortal_mem_start`).
* `immortal_three_mem` (given `NoThreeRelaxation`): without a `3` the orbit would be an infinite
  bounded word whose long prefixes all have curling number `2` or `≥ 4`.

So CNC reduces to starts containing both `2` and `3`, the case Chaffin–Sloane searched.

Evidence for `NoThreeRelaxation` (`scripts/gijswijt/relax_no3.py`, exhaustive DFS): with every prefix past
`L` having curling number in `{2} ∪ [4, B]`, the longest words are 22 (`L = 8`, binary and ternary,
`B = 4, 6`), 51 (`L = 12`, binary), 45 (`L = 10`, ternary, `B = 5`), the same extremal words as
the cube-free case (`cubeFree_squareEnding_finite`): fourth powers never help.  True CNC data
agrees: over `{2,4}`, `{2,5}`, `{2,4,5}`, `{2,4,5,6}` every start up to length 20/20/12/10 dies
within 5 steps (`scripts/gijswijt/alphaexh.py`).
-/

namespace LeanFormalizations.Gijswijt

/-- Square-ending words that never have curling number exactly 3 (bounded letters and
exponents) are finite. -/
def NoThreeRelaxation : Prop :=
  ∀ (w : ℕ → ℕ) (B L : ℕ), (∀ i, w i ≤ B) →
    ¬ ∀ n > L, curl (pre w n) = 2 ∨ (4 ≤ curl (pre w n) ∧ curl (pre w n) ≤ B)

/-- An immortal start contains `2`. -/
theorem immortal_two_mem (hMRS : Literature.MignosiRestivoSalemi) {S : List ℕ}
    (h : Immortal S) : 2 ∈ S := by
  obtain ⟨n, -, hn, -⟩ := immortal_tight_squares hMRS h 0
  exact hn ▸ immortal_mem_start h n

/-- An immortal start contains `3`, given the no-3 relaxation. -/
theorem immortal_three_mem (hR : NoThreeRelaxation) {S : List ℕ} (h : Immortal S) : 3 ∈ S := by
  by_contra h3
  apply hR (orbit S) S.sum S.length (fun i => List.le_sum_of_mem (orbit_mem_start h i))
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = S.length + n := ⟨m - S.length, by omega⟩
  rw [pre_orbit]
  have hmem := immortal_mem_start h n
  have hB : curl (ext S n) ≤ S.sum := List.le_sum_of_mem hmem
  have h1 := h n
  have h0 := one_le_curl (ext S n)
  have hne3 : curl (ext S n) ≠ 3 := fun he => h3 (he ▸ hmem)
  omega

/-- CNC holds for every start missing `2` or missing `3`. -/
theorem cnc_of_not_two_and_three (hMRS : Literature.MignosiRestivoSalemi)
    (hR : NoThreeRelaxation) {S : List ℕ} (hS : 2 ∉ S ∨ 3 ∉ S) : ¬ Immortal S := by
  intro h
  rcases hS with h2 | h3
  · exact h2 (immortal_two_mem hMRS h)
  · exact h3 (immortal_three_mem hR h)

/-- Believed: see the module docstring for evidence.  Implied by a cube-free
analogue plus "fourth powers never help". -/
theorem noThreeRelaxation : NoThreeRelaxation := by
  sorry

end LeanFormalizations.Gijswijt
