/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import LeanFormalizations.Probability.Gilbreath.Basic
import LeanFormalizations.Probability.Gilbreath.CFQuotDef
import LeanFormalizations.Probability.Gilbreath.CFReflectionEscape

/-!
# Headline statement: continued fractions (T2)

Headline names:

* `cfQuot` (the input sequence; part of the statement; defined in `CFQuotDef.lean`)
* `cf_diag_escapes_infinitelyOften` (T2)

Context: T1 (`Statement.lean`) is the i.i.d. Gauss-Kuzmin-tailed model.  T2 is the
deterministic-dynamics version: the partial quotients of Lebesgue-almost-every `x` are not
independent, but under the Gauss map they are ψ-mixing with exponentially decaying
coefficients, and bounded distortion gives `P(a (n+1) ≥ k | a 1, …, a n) ∈ [1/(3k), 2/k]`
uniformly in the past.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter

/-- **T2 (headline).**  For Lebesgue-almost-every `x ∈ (0, 1)`, the Gilbreath diagonal
of the continued-fraction partial quotients `a₁(x), a₂(x), …` leaves `{0, 1}` infinitely
often: Gilbreath's conjecture fails for the continued-fraction expansion of a.e. real.

Proof: T1's finite-prefix reflection, transported to continued fractions.  Reversing a
prefix of partial quotients distorts Lebesgue measure by at most a factor of `2`
(`CFReflection.lean`), and a Knopp-type zero-one law for the Gauss map
(`CFZeroOne.lean`) upgrades positive probability to probability one. -/
theorem cf_diag_escapes_infinitelyOften :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) := by
  exact cf_diag_escapes_by_reflection

end LeanFormalizations.Gilbreath
