/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.FiniteMean

/-!
# The i.i.d. dichotomy, conditional on CHT Theorem 1.3

Headline names: `eventually_binary_event_eq`,
`prob_eventually_binary_eq_zero_of_infiniteMean`,
`iid_ae_eventually_binary_iff_finiteMean`,
`iid_prob_eventually_binary_eq_one_iff_finiteMean`, `iid_prob_eventually_binary`.
Chase–Hunter–Tao Theorem 1.3 enters as the explicit hypothesis Prop
`CHTTheoremOneThree` (`CHT.lean`), never as an axiom.  `StatementCHT.lean`
proves that Prop and restates the dichotomy without it.
The infinite-mean direction uses the theorem in `StatementInfMean.lean`; it
does not require CHT or consecutive atoms.
-/

namespace LeanFormalizations.Gilbreath

universe u

open MeasureTheory ProbabilityTheory Filter

noncomputable section

/-- The set-valued description of eventual binarity agrees with the existing
measurable column event; the diagonal includes row zero. -/
theorem eventually_binary_event_eq {Ω : Type*} (X : ℕ → Ω → ℕ) :
    {ω | ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)} =
      binaryColumnEvent X 0 := by
  ext ω
  simp only [binaryColumnEvent, Set.mem_ofPred_eq, diag, Set.mem_insert_iff,
    Set.mem_singleton_iff, Nat.le_one_iff_eq_zero_or_eq_one]

/-- Infinite mean makes the eventually binary event null, without any support
restriction or appeal to the cited CHT hypothesis. -/
theorem prob_eventually_binary_eq_zero_of_infiniteMean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ¬Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω})) :
    μ {ω | ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [infiniteMean_diag_escapes_infinitelyOften μ X hX hindep hident hmean]
    with ω hω
  intro hbin
  obtain ⟨i, hi, hi'⟩ := (hω.and_eventually hbin).exists
  exact hi hi'

/-- **i.i.d. dichotomy (conditional on CHT).** If the common law
has two consecutive positive-mass atoms, the diagonal is almost surely eventually
binary if and only if its survival probabilities are summable (finite mean). -/
theorem iid_ae_eventually_binary_iff_finiteMean
    (hCHT : CHTTheoremOneThree.{u})
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1}) :
    (∀ᵐ ω ∂μ, ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)) ↔
      Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}) := by
  refine ⟨?_, ae_eventually_binary_of_finiteMean hCHT μ X hX hindep hident hadj⟩
  intro hbin
  by_contra hmean
  obtain ⟨ω, hb, he⟩ := (hbin.and
    (infiniteMean_diag_escapes_infinitelyOften μ X hX hindep hident hmean)).exists
  obtain ⟨i, hi, hi'⟩ := (he.and_eventually hb).exists
  exact hi hi'

/-- Probability-one form of the conditional i.i.d. dichotomy. -/
theorem iid_prob_eventually_binary_eq_one_iff_finiteMean
    (hCHT : CHTTheoremOneThree.{u})
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1}) :
    μ {ω | ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)} = 1 ↔
      Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}) := by
  rw [← mem_ae_iff_prob_eq_one (by
    rw [eventually_binary_event_eq]
    exact measurableSet_binaryColumnEvent X hX 0)]
  exact iid_ae_eventually_binary_iff_finiteMean hCHT μ X hX hindep hident hadj

open scoped Classical in
/-- **Probability 0–1 form.** Under consecutive atoms and CHT, the
eventually binary event has probability one for finite mean and zero otherwise. -/
theorem iid_prob_eventually_binary
    (hCHT : CHTTheoremOneThree.{u})
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1}) :
    μ {ω | ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ)} =
      if Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}) then 1 else 0 := by
  classical
  split_ifs with hmean
  · exact (iid_prob_eventually_binary_eq_one_iff_finiteMean
      hCHT μ X hX hindep hident hadj).mpr hmean
  · exact prob_eventually_binary_eq_zero_of_infiniteMean μ X hX hindep hident hmean

end

end LeanFormalizations.Gilbreath
