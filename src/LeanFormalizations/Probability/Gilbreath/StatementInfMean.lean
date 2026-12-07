/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.InfMeanEscape

/-!
# Headline statement: infinite mean

Headline name: `infiniteMean_diag_escapes_infinitelyOften`.  Infinite mean is
expressed by the nonsummability of the real survival probabilities of the common
natural law.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory ProbabilityTheory Filter

/-- **Infinite mean forces escape.** For i.i.d. natural-valued inputs with
infinite mean, the Gilbreath diagonal leaves `{0,1}` infinitely often almost surely. -/
theorem infiniteMean_diag_escapes_infinitelyOften
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ¬Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω})) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  exact infiniteMean_diag_escapes_by_reflection μ X hX hindep hident hmean

/-- The original T1 conclusion derived from the infinite-mean theorem. -/
theorem heavyTail_diag_escapes_via_infiniteMean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω}) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  exact infiniteMean_diag_escapes_infinitelyOften μ X hX hindep hident
    (not_summable_natTail_of_heavyTail μ (X 0) c hc htail)

end LeanFormalizations.Gilbreath
