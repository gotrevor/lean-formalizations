/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Sequence

/-!
# Where the first 5 appears

Headline (new, 2026-10-06): the first 5 in Gijswijt's sequence sits at a position with exactly
125857689874791897769334 decimal digits; its index in van de Pol's block numbering is
`t(1,5) = 418090195952691922788354`, which confirms the exponent van de Bult et al. predicted from
their tabular construction ("we omit the details").

Believed, not yet proved in Lean.  English proof: `docs/notes/gijswijt.md` (reduction via van de Pol
Lemmas 5, 9, 16a; base-3 letter model of `A⁽²⁾`; defect lemma `N(u+1) = 2N(u) - d(u)`).  Evidence:
the letter model matches brute force for `N(2..15)`, the rebuilt block lengths match direct
generation for `t ≤ 16`, and `N(80) = 418090195952691922788353` equals vdB's exponent digit for
digit.  Steps 3–4 of the note have not been refereed.
-/

namespace LeanFormalizations.Gijswijt

/-- The first 5 in Gijswijt's sequence is at a (1-indexed) position with exactly
125857689874791897769334 decimal digits. -/
theorem first_five_digits :
    ∃ p, A p = 5 ∧ (∀ i < p, A i ≠ 5) ∧
      (Nat.digits 10 (p + 1)).length = 125857689874791897769334 := by
  sorry

end LeanFormalizations.Gijswijt
