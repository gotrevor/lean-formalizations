/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.ConditionalTrials
import LeanFormalizations.Probability.Gilbreath.ParityEscape
import LeanFormalizations.Probability.Gilbreath.CFCylinderLaw

/-!
# Constant blocks and nonzero diagonal entries under conditional minorization

The i.i.d. `ae_constant_blocks` / `ae_frequently_diag_ne_zero_of_two_atoms`
(`ParityEscape.lean`) only use one-step recurrence on predictable opportunities, which
`ae_frequently_predictable_atom_of_conditionalLowerBound` supplies for dependent processes.

**CF consequence (unconditional):** for Lebesgue-a.e. `x ∈ (0,1)`, the Gilbreath diagonal of
the CF partial quotients is nonzero infinitely often (`cf_ae_frequently_diag_ne_zero`).  This
is a proved partial T2: the diagonal cannot be eventually `0`; T2 asks for more, namely that it
is not eventually in `{0,1}`.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- Under a positive conditional atom minorant, a.s. the atom occurs in blocks of every
prescribed length ending at infinitely many times. -/
theorem ae_frequently_constant_block_of_conditionalLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (p : ℕ → ℝ) (hminor : ConditionalAtomLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X p)
    (r : ℕ) (hr : 0 < p r) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, k ≤ n ∧ ∀ j, j ≤ k → X (n - j) ω = r := by
  induction k with
  | zero =>
      have ht := ae_frequently_predictable_atom_of_conditionalLowerBound μ X hX p hminor r hr
        (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
      filter_upwards [ht] with ω hω
      have hf := hω (Frequently.of_forall (fun _ ↦ Set.mem_univ _))
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, _, hx⟩ := frequently_atTop.1 hf N
      refine ⟨n + 1, by omega, by omega, ?_⟩
      intro j hj
      have hj0 : j = 0 := by omega
      simpa [hj0] using hx
  | succ k ih =>
      let A : ℕ → Set Ω := fun n ↦ {ω | k ≤ n ∧ ∀ j, j ≤ k → X (n - j) ω = r}
      have hA : ∀ n, MeasurableSet[Filtration.natural X
          (fun i ↦ (hX i).stronglyMeasurable) n] (A n) := by
        intro n
        change MeasurableSet[Filtration.natural X
          (fun i ↦ (hX i).stronglyMeasurable) n] ({_ω : Ω | k ≤ n} ∩
          {ω | ∀ j, j ≤ k → X (n - j) ω = r})
        apply MeasurableSet.inter (MeasurableSet.const _)
        simp only [Set.ofPred_forall]
        apply MeasurableSet.iInter
        intro j
        apply MeasurableSet.iInter
        intro _hj
        have hm := Filtration.stronglyAdapted_natural
          (fun i ↦ (hX i).stronglyMeasurable) (n - j)
        exact ((Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)).mono
          (Nat.sub_le n j)) _ (hm.measurable (measurableSet_singleton r))
      have ht := ae_frequently_predictable_atom_of_conditionalLowerBound μ X hX p hminor r hr
        A hA
      filter_upwards [ih, ht] with ω hi htω
      have hf := htω hi
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, ⟨hkn, hrun⟩, hx⟩ := frequently_atTop.1 hf N
      refine ⟨n + 1, by omega, by omega, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hx
      | succ j => simpa using hrun j (by omega)

/-- Constant blocks of every finite length, simultaneously, almost surely. -/
theorem ae_constant_blocks_of_conditionalLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (p : ℕ → ℝ) (hminor : ConditionalAtomLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X p)
    (r : ℕ) (hr : 0 < p r) :
    ∀ᵐ ω ∂μ, ∀ k, ∃ n, ∀ j, j ≤ k → X (n + j) ω = r := by
  have hall := ae_all_iff.2 fun k ↦
    ae_frequently_constant_block_of_conditionalLowerBound μ X hX p hminor r hr k
  filter_upwards [hall] with ω hω
  intro k
  obtain ⟨n, hn, hrun⟩ := (hω k).exists
  refine ⟨n - k, ?_⟩
  intro j hj
  have h := hrun (k - j) (Nat.sub_le k j)
  rwa [show n - (k - j) = n - k + j by omega] at h

/-- Two distinct conditionally minorized letters force infinitely many nonzero diagonal
entries, almost surely.  No independence is used. -/
theorem ae_frequently_diag_ne_zero_of_conditionalLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (p : ℕ → ℝ) (hminor : ConditionalAtomLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X p)
    (r s : ℕ) (hrs : r ≠ s) (hr : 0 < p r) (hs : 0 < p s) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ≠ 0 := by
  filter_upwards [ae_constant_blocks_of_conditionalLowerBound μ X hX p hminor r hr,
    ae_constant_blocks_of_conditionalLowerBound μ X hX p hminor s hs] with ω hbr hbs
  by_contra hf
  have hz : ∀ᶠ n in atTop, diag (fun j ↦ X j ω) n = 0 := by
    simpa using Filter.not_frequently.mp hf
  have hc := eq_const_of_eventually_diag_zero (fun j ↦ X j ω) r hbr hz
  obtain ⟨n, hn⟩ := hbs 0
  have he := hn 0 le_rfl
  simp only [Nat.add_zero] at he
  exact hrs ((hc n).symm.trans he)

/-- **Partial T2, unconditional.**  For Lebesgue-a.e. `x ∈ (0,1)`, the Gilbreath diagonal of
the continued-fraction partial quotients is nonzero infinitely often. -/
theorem cf_ae_frequently_diag_ne_zero :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ≠ 0 :=
  ae_frequently_diag_ne_zero_of_conditionalLowerBound cfLebesgue (fun n x ↦ cfQuot x n)
    measurable_cfQuot cfDigitMinorant cf_conditionalBounds.2 1 2 (by norm_num)
    ((cfDigitMinorant_pos_iff 1).2 le_rfl) ((cfDigitMinorant_pos_iff 2).2 (by norm_num))

/-- Every positive digit occurs in arbitrarily long runs, for Lebesgue-a.e. `x`. -/
theorem cf_ae_constant_blocks (r : ℕ) (hr : 1 ≤ r) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ k, ∃ n, ∀ j, j ≤ k → cfQuot x (n + j) = r :=
  ae_constant_blocks_of_conditionalLowerBound cfLebesgue (fun n x ↦ cfQuot x n)
    measurable_cfQuot cfDigitMinorant cf_conditionalBounds.2 r
    ((cfDigitMinorant_pos_iff r).2 hr)

end
end LeanFormalizations.Gilbreath
