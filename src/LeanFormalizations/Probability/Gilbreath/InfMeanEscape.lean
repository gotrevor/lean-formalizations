/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.ReflectionEscape
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Infinite-mean escape

The spike mechanism uses the exact tail at its predictable threshold. Reflection
and marginal divergence work for any nonsummable tail, without a `c/k` bound.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory Finset

noncomputable section

/-- The real-valued survival function of a natural-valued random variable. -/
def natTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℕ) (k : ℕ) : ℝ :=
  μ.real {ω | k ≤ Y ω}

theorem natTail_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℕ) (k : ℕ) : 0 ≤ natTail μ Y k := measureReal_nonneg

theorem antitone_natTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (Y : Ω → ℕ) : Antitone (natTail μ Y) := by
  intro i j hij
  exact measureReal_mono (fun ω hω ↦ hij.trans hω)

/-- Sampling a decreasing tail on `2n+4` preserves summability in both directions. -/
theorem summable_natTail_two_mul_add_four_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℕ) :
    Summable (fun n ↦ natTail μ Y (2 * n + 4)) ↔ Summable (natTail μ Y) := by
  rw [← summable_indicator_mod_iff_summable 2 4 (natTail μ Y)]
  exact summable_indicator_mod_iff (antitone_natTail μ Y) (4 : ZMod 2)

/-- A nonsummable natural tail has positive mass beyond every finite threshold. -/
theorem natTail_pos_of_not_summable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℕ) (hmean : ¬Summable (natTail μ Y)) (k : ℕ) :
    0 < natTail μ Y k := by
  by_contra hk
  apply hmean
  apply summable_of_ne_finset_zero (s := range k)
  intro n hn
  exact le_antisymm ((antitone_natTail μ Y (by simpa using hn)).trans (le_of_not_gt hk))
    (natTail_nonneg μ Y n)

/-- Infinite mean supplies the two distinct atoms needed by the spatial zero-one law. -/
theorem infiniteMean_has_two_atoms
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℕ) (hmean : ¬Summable (natTail μ Y)) :
    ∃ r s, r < s ∧ 0 < μ.real {ω | Y ω = r} ∧ 0 < μ.real {ω | Y ω = s} := by
  obtain ⟨r, _, hr⟩ := exists_pos_atom_ge_of_tail_pos μ Y 0 (by simp)
  obtain ⟨s, hs, hspos⟩ := exists_pos_atom_ge_of_tail_pos μ Y (r + 1)
    (natTail_pos_of_not_summable μ Y hmean (r + 1))
  exact ⟨r, s, by omega, hr, hspos⟩

/-- Exact conditional spike probability, first on a fixed antidiagonal fiber. -/
theorem condExp_spikeEvent_eq_natTail_on_fiber
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) (n k : ℕ) :
    ∀ᵐ ω ∂μ, antidiagProcess X n ω = k →
      μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] ω =
          natTail μ (X 0) (antidiagProcess X n ω + 2) := by
  let hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural X hXs
  let A : Set Ω := {ω | antidiagProcess X n ω = k}
  let B : Set Ω := {ω | k + 2 ≤ X (n + 1) ω}
  have hS : StronglyMeasurable[ℱ n] (antidiagProcess X n) :=
    stronglyMeasurable_antidiagProcess_natural X hX n
  have hA : MeasurableSet[ℱ n] A := hS.measurable (measurableSet_singleton k)
  have hB : MeasurableSet B := measurableSet_le measurable_const (hX (n + 1))
  have hspike : MeasurableSet (spikeEvent X n) := by
    exact measurableSet_le ((hS.mono (ℱ.le n)).measurable.add measurable_const) (hX (n + 1))
  have he : A.indicator ((spikeEvent X n).indicator (fun _ ↦ (1 : ℝ))) =
      A.indicator (B.indicator (fun _ ↦ (1 : ℝ))) := by
    funext ω
    by_cases hω : ω ∈ A
    · have hk : antidiagProcess X n ω = k := hω
      simp [Set.indicator_apply, hω, spikeEvent, B, hk]
    · simp [hω]
  have hpS := condExp_indicator ((integrable_const (μ := μ) (1 : ℝ)).indicator hspike) hA
  have hpB := condExp_indicator ((integrable_const (μ := μ) (1 : ℝ)).indicator hB) hA
  rw [he] at hpS
  have hcondB : μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun _ ↦ natTail μ (X 0) (k + 2) := by
    have hBcomap : MeasurableSet[MeasurableSpace.comap (X (n + 1)) inferInstance] B :=
      measurableSet_le measurable_const (comap_measurable (X (n + 1)))
    have hIndep : Indep (MeasurableSpace.comap (X (n + 1)) inferInstance) (ℱ n) μ :=
      indep_comap_natural_nat_of_lt hXs hindep n.lt_succ_self
    refine (condExp_indep_eq (hX (n + 1)).comap_le (ℱ.le n)
      (stronglyMeasurable_one.indicator hBcomap) hIndep).trans ?_
    have hmeasure : μ B = μ {ω | k + 2 ≤ X 0 ω} :=
      (hident (n + 1)).measure_preimage_eq measurableSet_Ici
    have hi : μ[B.indicator (fun _ ↦ (1 : ℝ))] = natTail μ (X 0) (k + 2) := by
      rw [integral_indicator_const 1 hB, smul_eq_mul, mul_one]
      exact congrArg ENNReal.toReal hmeasure
    exact Eventually.of_forall (fun _ ↦ hi)
  filter_upwards [hpS, hpB, hcondB] with ω hSω hBω hcondω hk
  have hω : ω ∈ A := hk
  simp only [Set.indicator_of_mem hω] at hSω hBω
  change μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω = _
  rw [← hSω, hBω, hcondω, hk]

/-- The exact tail, evaluated at the predictable threshold, is the conditional
probability of a spike. This identity has no moment or lower-tail hypothesis. -/
theorem condExp_spikeEvent_eq_natTail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) (n : ℕ) :
    μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) |
      Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] =ᵐ[μ]
        fun ω ↦ natTail μ (X 0) (antidiagProcess X n ω + 2) := by
  have hall := ae_all_iff.2 (fun k ↦
    condExp_spikeEvent_eq_natTail_on_fiber μ X hX hindep hident n k)
  filter_upwards [hall] with ω hω
  exact hω (antidiagProcess X n ω) rfl

/-- Divergence of the exact predictable spike probabilities forces escape. -/
theorem ae_diag_escapes_of_not_summable_natTail_antidiag
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hdiv : ∀ᵐ ω ∂μ, ¬Summable (fun n ↦ natTail μ (X 0) (antidiagProcess X n ω + 2))) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  have hs : ∀ n, MeasurableSet[ℱ n] (shiftedSpikeEvent X n) :=
    measurableSet_shiftedSpikeEvent_natural X hX
  have hlevy := ae_mem_limsup_atTop_iff μ hs
  have hcond := ae_all_iff.2 (condExp_spikeEvent_eq_natTail μ X hX hindep hident)
  filter_upwards [hlevy, hcond, hdiv] with ω hlevyω hcondω hdivω
  change ∀ n, μ[(spikeEvent X n).indicator 1 | ℱ n] ω =
    natTail μ (X 0) (antidiagProcess X n ω + 2) at hcondω
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n ↦ natTail_nonneg μ (X 0) (antidiagProcess X n ω + 2))).1 hdivω
  have hlim : ω ∈ limsup (shiftedSpikeEvent X) atTop := hlevyω.2 (by
    simpa only [shiftedSpikeEvent, hcondω] using ht)
  exact (mem_limsup_iff_frequently_mem.1 hlim).mono
    (fun n hn ↦ shiftedSpikeEvent_subset_escapeEvent X n hn)

/-- Under almost-sure eventual binarity, reflection makes the exact spike
probabilities nonsummable for every infinite-mean common law. -/
theorem ae_not_summable_natTail_antidiag_of_ae_binary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ¬Summable (natTail μ (X 0)))
    (hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0) :
    ∀ᵐ ω ∂μ, ¬Summable (fun n ↦ natTail μ (X 0) (antidiagProcess X n ω + 2)) := by
  refine ae_not_summable_of_vanishing_lowerTail μ
    (fun n ω ↦ natTail μ (X 0) (antidiagProcess X n ω + 2)) ?_
    (fun n ω ↦ natTail_nonneg μ (X 0) _) (fun n ↦ natTail μ (X 0) (2 * n + 4))
    (fun n ↦ natTail_nonneg μ (X 0) _) ?_ ?_
  · intro n
    have hm := (stronglyMeasurable_antidiagProcess_natural X hX n).mono
      ((Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)).le n)
    exact (Measurable.of_discrete : Measurable (fun k : ℕ ↦ natTail μ (X 0) (k + 2))).comp
      hm.measurable
  · exact fun hs ↦ hmean ((summable_natTail_two_mul_add_four_iff μ (X 0)).1 hs)
  · apply squeeze_zero (fun n ↦ measureReal_nonneg) _
      (tendsto_antidiag_large_probability_zero_of_ae_binary μ X hX hindep hident hbin)
    intro n
    refine measureReal_mono ?_ (by finiteness)
    intro ω hω
    change 2 * n + 2 < antidiagProcess X n ω
    by_contra h
    exact (not_lt_of_ge (antitone_natTail μ (X 0) (by omega))) hω

/-- Infinite mean implies infinitely many diagonal escapes, by the spatial
zero-one law, reflection, marginal divergence, and conditional Borel-Cantelli. -/
theorem infiniteMean_diag_escapes_by_reflection
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : ¬Summable (natTail μ (X 0))) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  obtain ⟨r, s, hrs, hr, hs⟩ := infiniteMean_has_two_atoms μ (X 0) hmean
  rcases measure_binaryColumnEvent_zero_or_one μ X hX hindep hident r s
    (Nat.ne_of_lt hrs) hr hs with hz | ho
  · have hnot : ∀ᵐ ω ∂μ, ω ∉ binaryColumnEvent X 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    exact hnot.mono fun ω hω ↦ (not_mem_binaryColumnEvent_zero_iff X ω).1 hω
  · have hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0 :=
      (mem_ae_iff_prob_eq_one (measurableSet_binaryColumnEvent X hX 0)).2 ho
    exact ae_diag_escapes_of_not_summable_natTail_antidiag μ X hX hindep hident
      (ae_not_summable_natTail_antidiag_of_ae_binary μ X hX hindep hident hmean hbin)

/-- T1's harmonic lower bound implies the infinite-mean hypothesis. -/
theorem not_summable_natTail_of_heavyTail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℕ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ Y ω}) :
    ¬Summable (natTail μ Y) := by
  intro hs
  have hshift : Summable (fun n ↦ natTail μ Y (n + 1)) := (summable_nat_add_iff 1).2 hs
  have hh : Summable (fun n : ℕ ↦ c / (n + 1)) :=
    hshift.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ by
      simpa only [natTail, Nat.cast_add, Nat.cast_one] using htail (n + 1) (by omega))
  have hh' : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) := by
    convert hh.mul_left c⁻¹ using 1
    funext n
    simp [div_eq_mul_inv, ← mul_assoc, hc.ne']
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using hh')

end
end LeanFormalizations.Gilbreath
