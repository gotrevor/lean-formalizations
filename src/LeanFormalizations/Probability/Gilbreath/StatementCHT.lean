/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.StatementDichotomy
import LeanFormalizations.Probability.Gilbreath.TowerStabilization

/-!
# CHT Theorem 1.3 proved, and the unconditional i.i.d. dichotomy

`CHTTheoremOneThree` (`CHT.lean`) is the Lean transcription of Chase–Hunter–Tao
Theorem 1.3, and the dichotomy theorems in `StatementDichotomy.lean` take it as an
explicit hypothesis.  This file supplies that hypothesis as a theorem and restates
the dichotomy with no cited premise.

The proof of `CHTTheoremOneThree` is in `TowerSkeleton.lean`, `TowerBound.lean`
and `TowerStabilization.lean`.  It follows the tower strategy of
Chase–Hunter–Tao, arXiv:2607.08712, Section 4, and reveals the inputs along
the tower's own path.
-/

namespace LeanFormalizations.Gilbreath

universe u

open MeasureTheory ProbabilityTheory Filter

noncomputable section

/-- **Chase–Hunter–Tao Theorem 1.3, proved.**  The statement
`CHTTheoremOneThree`, with no hypothesis. -/
theorem cht_theorem_one_three : CHTTheoremOneThree.{u} := chtTheoremOneThree

/-- **Unconditional i.i.d. dichotomy.**  If the common law has two
consecutive positive-mass atoms, the diagonal is almost surely eventually
binary if and only if the survival probabilities are summable (finite mean). -/
theorem iid_ae_eventually_binary_iff_finiteMean_unconditional
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1}) :
    (∀ᵐ ω ∂μ, ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)) ↔
      Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}) :=
  iid_ae_eventually_binary_iff_finiteMean chtTheoremOneThree μ X hX hindep hident hadj

/-- Probability-one form of the unconditional i.i.d. dichotomy. -/
theorem iid_prob_eventually_binary_eq_one_iff_finiteMean_unconditional
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1}) :
    μ {ω | ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)} = 1 ↔
      Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}) :=
  iid_prob_eventually_binary_eq_one_iff_finiteMean chtTheoremOneThree μ X hX hindep hident hadj

open scoped Classical in
/-- **Unconditional probability 0–1 form.**  Under consecutive atoms the
eventually binary event has probability one for finite mean and zero
otherwise. -/
theorem iid_prob_eventually_binary_unconditional
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1}) :
    μ {ω | ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)} =
      if Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}) then 1 else 0 :=
  iid_prob_eventually_binary chtTheoremOneThree μ X hX hindep hident hadj

end

end LeanFormalizations.Gilbreath
