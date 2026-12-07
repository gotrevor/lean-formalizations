/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Sequence

/-!
# Where the first 6 appears

New (2026-10-06).  With `t26` = t(2,6), the index of the block of `A⁽²⁾` ending at its first 6,
the first 6 of Gijswijt's sequence is at a position `P` with
`log₂ log₂ P = t26 - 1 + log₂ c₁`, `c₁ = 0.6916722087811261533875…`.  Since
`log₂ c₁ ≈ -0.53`, `⌊log₂ ⌊log₂ P⌋⌋ = t26 - 2`.

Believed, not yet proved in Lean.  English proof: `docs/notes/gijswijt.md` (level-m recurrence
`N_m(u+1) = (m+1) N_m(u) - m·pw_m(u)` for m ≥ 2, plus the level-1 defect lemma of
`docs/notes/gijswijt.md`).  Evidence: the recurrence matches brute force for m = 2 (u ≤ 11) and m = 3
(u ≤ 6), and `t(3,6) = 1022` matches the first 6 of `A⁽⁴⁾` at 3908 = β⁽⁴⁾(6).
-/

namespace LeanFormalizations.Gijswijt

/-- t(2,6): the first 6 of `A⁽²⁾` ends block `B⁽²⁾_{t26}`.  A 488-digit integer. -/
def t26 : ℕ := 13483569479339273675446686968791145359993793284908039947096545428619277013743326466251155151507854347334130864854389002835895147844764831036005405996805848849340696345958358864943870695597613141791373429754438437392315921833568601273086728444049348230592555180815187996547912201583134223168187101236395943302170832144646625196606189518422319964800554682519286572671356060734361883982637633442077163193079245093276309245111254323807403092753869238914032486107895028658927006829922041535020

/-- The first 6 of Gijswijt's sequence: `⌊log₂ ⌊log₂ P⌋⌋ = t(2,6) - 2` for its 1-indexed position `P`. -/
theorem first_six_loglog :
    ∃ p, A p = 6 ∧ (∀ i < p, A i ≠ 6) ∧ Nat.log 2 (Nat.log 2 (p + 1)) = t26 - 2 := by
  sorry

/-- `A⁽²⁾`: the first 4 is at (1-indexed) position 42. -/
theorem first_four_A2 : (prefixM 2 42).getLast? = some 4 ∧ 4 ∉ prefixM 2 41 := by
  native_decide

/-- `A⁽³⁾`: the first 5 is at (1-indexed) position 343 = β⁽³⁾(5); vdB eq. (47). -/
theorem first_five_A3 : (prefixM 3 343).getLast? = some 5 ∧ 5 ∉ prefixM 3 342 := by
  native_decide

end LeanFormalizations.Gijswijt
