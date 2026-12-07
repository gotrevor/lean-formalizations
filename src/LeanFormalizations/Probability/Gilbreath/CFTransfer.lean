/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CFDynamics
import LeanFormalizations.Probability.Gilbreath.ConditionalTrials

/-!
# The conditional-input route to the T2 conclusion

This module instantiates the dependent-process results with the actual `cfQuot` and
Lebesgue measure on `(0,1)`. The CF conditional probability bounds remain explicit hypotheses;
no literature fact is installed as an axiom. The failure-localized reciprocal premise is the
remaining escape mechanism, not a claim of a strictly weaker problem than T2.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- The probability measure in the T2 statement. -/
def cfLebesgue : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

instance isProbabilityMeasure_cfLebesgue : IsProbabilityMeasure cfLebesgue := by
  constructor
  simp [cfLebesgue, Real.volume_Ioo]

/-- The observed CF digits through time `n`. -/
def cfFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
  Filtration.natural (fun n x ↦ cfQuot x n) (fun n ↦ (measurable_cfQuot n).stronglyMeasurable)

/-- **CF input obligation.** Bounded distortion should supply this for some `c > 0`.
This is an explicit hypothesis, not an assertion that the classical cylinder argument has
already been translated to conditional expectations of the input. -/
def CFConditionalTailBound (c : ℝ) : Prop :=
  ConditionalTailLowerBound cfLebesgue cfFiltration (fun n x ↦ cfQuot x n) c

/-- **CF atom input obligation.** For example, the expected bounded-distortion minorant is
`p r = 1/(3*r^2)` for positive `r`, with `p 0 = 0`. This module does not prove that bound. -/
def CFConditionalAtomBound (p : ℕ → ℝ) : Prop :=
  ConditionalAtomLowerBound cfLebesgue cfFiltration (fun n x ↦ cfQuot x n) p

/-- A measure-level interface for CF bounded distortion. A cylinder formulation must first
be extended to every event measurable in the finite observed past. This is an unproved input
Prop; it asserts no Gauss invariance or mixing beyond these two intersection estimates. -/
structure CFPastEventBounds (c : ℝ) (p : ℕ → ℝ) : Prop where
  tail : ∀ n k : ℕ, 1 ≤ k → ∀ A, MeasurableSet[cfFiltration n] A →
    (c / k) * cfLebesgue.real A ≤ cfLebesgue.real (A ∩ {x | k ≤ cfQuot x (n + 1)})
  atom : ∀ n r : ℕ, ∀ A, MeasurableSet[cfFiltration n] A →
    p r * cfLebesgue.real A ≤ cfLebesgue.real (A ∩ {x | cfQuot x (n + 1) = r})

/-- CF distortion estimates on past-event intersections supply both conditional inputs. -/
theorem CFPastEventBounds.conditionalBounds {c : ℝ} {p : ℕ → ℝ}
    (h : CFPastEventBounds c p) : CFConditionalTailBound c ∧ CFConditionalAtomBound p := by
  constructor
  · intro n k hk
    exact condExp_indicator_lowerBound_of_inter_measure cfLebesgue (cfFiltration.le n)
      {x | k ≤ cfQuot x (n + 1)} (measurableSet_le measurable_const (measurable_cfQuot _))
      (c / k) (h.tail n k hk)
  · intro n r
    exact condExp_indicator_lowerBound_of_inter_measure cfLebesgue (cfFiltration.le n)
      {x | cfQuot x (n + 1) = r} ((measurable_cfQuot _) (measurableSet_singleton r))
      (p r) (h.atom n r)

/-- The T2 conclusion follows from a positive conditional tail bound and the
failure-localized reciprocal mechanism. Independence and Gauss invariance are not needed
once the bound is stated directly for restricted Lebesgue measure. -/
theorem cf_diag_escapes_of_conditionalTail_reciprocal
    (c : ℝ) (hc : 0 < c) (htail : CFConditionalTailBound c)
    (hrecip : ∀ᵐ x ∂cfLebesgue,
      (¬∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) →
        ¬Summable (fun n ↦ (1 : ℝ) / (antidiag (cfQuot x) n + 2))) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) := by
  exact conditionalTail_diag_escapes_of_not_summable_antidiag_on_noEscape
    cfLebesgue (fun n x ↦ cfQuot x n) measurable_cfQuot c hc htail hrecip

/-- Under the CF conditional atom bound, every fixed word of minorized digits is eventually
counterfactually safe on a failure path. The cutoff can depend on the word. -/
theorem cf_ae_noEscape_wordRunSafe_of_conditionalAtomBound
    (p : ℕ → ℝ) (hminor : CFConditionalAtomBound p) :
    ∀ᵐ x ∂cfLebesgue,
      (¬∃ᶠ n in atTop, diag (cfQuot x) n ∉ ({0, 1} : Set ℕ)) →
      ∀ w : List ℕ, (∀ r ∈ w, 0 < p r) → WordRunSafe (cfQuot x) w := by
  exact ae_noEscape_wordRunSafe_all_of_conditionalLowerBound
    cfLebesgue (fun n x ↦ cfQuot x n) measurable_cfQuot p hminor

/-- The reciprocal mechanism may use every fixed support-word constraint provided by the
CF atom bound. This does not supply a budget for state-dependent or growing words. -/
theorem cf_diag_escapes_of_conditionalBounds_wordSafe_reciprocal
    (c : ℝ) (hc : 0 < c) (htail : CFConditionalTailBound c)
    (p : ℕ → ℝ) (hminor : CFConditionalAtomBound p)
    (hrecip : ∀ᵐ x ∂cfLebesgue,
      (¬∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) →
      (∀ w : List ℕ, (∀ r ∈ w, 0 < p r) → WordRunSafe (cfQuot x) w) →
        ¬Summable (fun n ↦ (1 : ℝ) / (antidiag (cfQuot x) n + 2))) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) := by
  apply cf_diag_escapes_of_conditionalTail_reciprocal c hc htail
  filter_upwards [hrecip, cf_ae_noEscape_wordRunSafe_of_conditionalAtomBound p hminor]
    with x hr hs
  exact fun hno ↦ hr hno (hs hno)

end
end LeanFormalizations.Gilbreath
