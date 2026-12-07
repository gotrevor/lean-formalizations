/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.SpatialEscape

/-!
# Divergence from marginal lower bounds

No independence is needed: if a random nonnegative term lies above a divergent
deterministic weight with probability tending to one, its series diverges almost
surely. The proof localizes to sets on which all partial sums have a fixed bound.
-/

namespace LeanFormalizations.Gilbreath
open Filter MeasureTheory Finset

noncomputable section

/-- A marginal lower bound holding with probability tending to one forces
almost-sure divergence of a nonnegative series. Dependence between terms is
arbitrary. The conclusion concerns the series, not eventual termwise domination. -/
theorem ae_not_summable_of_vanishing_lowerTail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n ω, 0 ≤ f n ω)
    (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw : ¬ Summable w)
    (hsmall : Tendsto (fun n ↦ μ.real {ω | f n ω < w n}) atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ f n ω) := by
  classical
  let B : ℕ → Set Ω := fun K ↦ {ω | ∀ N, (∑ i ∈ range N, f i ω) ≤ K}
  have hBm : ∀ K, MeasurableSet (B K) := by
    intro K
    simp only [B, Set.ofPred_forall]
    exact MeasurableSet.iInter fun N ↦ measurableSet_le
      (Finset.measurable_sum _ (fun i _ ↦ hf i)) measurable_const
  have hBzero : ∀ K, μ (B K) = 0 := by
    intro K
    by_contra hpos
    have hp : 0 < μ.real (B K) :=
      lt_of_le_of_ne (measureReal_nonneg) (Ne.symm (by
        intro h
        exact hpos ((measureReal_eq_zero_iff).1 h)))
    let A : ℕ → Set Ω := fun n ↦ {ω | f n ω < w n}
    have hAm : ∀ n, MeasurableSet (A n) :=
      fun n ↦ measurableSet_lt (hf n) measurable_const
    let g : ℕ → Ω → ℝ := fun n ↦ (B K \ A n).indicator (fun _ ↦ w n)
    have hgint : ∀ n, Integrable (g n) μ :=
      fun n ↦ (integrable_const _).indicator ((hBm K).diff (hAm n))
    have hgle : ∀ n ω, g n ω ≤ f n ω := by
      intro n ω
      by_cases hω : ω ∈ B K \ A n
      · simp only [g, Set.indicator_of_mem hω]
        exact le_of_not_gt hω.2
      · simp only [g, Set.indicator_of_notMem hω]
        exact hf0 n ω
    have hgsum : ∀ N ω, (∑ i ∈ range N, g i ω) ≤ (K : ℝ) := by
      intro N ω
      by_cases hω : ω ∈ B K
      · exact (sum_le_sum (fun i _ ↦ hgle i ω)).trans (hω N)
      · have hz : ∀ i, g i ω = 0 := by
          intro i
          exact Set.indicator_of_notMem (show ω ∉ B K \ A i from fun h ↦ hω h.1) _
        simp [hz]
    have hgintegral : ∀ n, (∫ ω, g n ω ∂μ) = μ.real (B K \ A n) * w n := by
      intro n
      exact (integral_indicator_const _ ((hBm K).diff (hAm n))).trans (by rfl)
    have hsum : Summable (fun n ↦ μ.real (B K \ A n) * w n) := by
      apply summable_of_sum_range_le (c := (K : ℝ))
      · intro n
        exact mul_nonneg measureReal_nonneg (hw0 n)
      · intro N
        simp_rw [← hgintegral]
        rw [← integral_finsetSum _ (fun i _ ↦ hgint i)]
        exact (integral_mono (integrable_finsetSum _ (fun i _ ↦ hgint i))
          (integrable_const (K : ℝ)) (hgsum N)).trans_eq (by simp)
    have hevent : ∀ᶠ n in atTop, μ.real (B K) / 2 ≤ μ.real (B K \ A n) := by
      have hp2 : (0 : ℝ) < μ.real (B K) / 2 := by linarith
      have ht : ∀ᶠ n in atTop, μ.real (A n) < μ.real (B K) / 2 :=
        hsmall (Iio_mem_nhds hp2)
      filter_upwards [ht] with n hn
      have he := measureReal_inter_add_sdiff (μ := μ) (s := B K) (hAm n)
      have hi : μ.real (B K ∩ A n) ≤ μ.real (A n) :=
        measureReal_mono Set.inter_subset_right
      linarith
    apply hw
    apply (hsum.mul_left (2 / μ.real (B K))).of_norm_bounded_eventually_nat
    filter_upwards [hevent] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 n)]
    have hh : (μ.real (B K) / 2) * w n ≤ μ.real (B K \ A n) * w n :=
      mul_le_mul_of_nonneg_right hn (hw0 n)
    calc
      w n = (2 / μ.real (B K)) * ((μ.real (B K) / 2) * w n) := by field_simp
      _ ≤ (2 / μ.real (B K)) * (μ.real (B K \ A n) * w n) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
  have hall : ∀ᵐ ω ∂μ, ∀ K, ω ∉ B K := by
    apply ae_all_iff.2
    intro K
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hBzero K
  filter_upwards [hall] with ω hω
  intro hs
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' n, f n ω)
  apply hω K
  intro N
  exact (hs.sum_le_tsum (range N) (fun n _ ↦ hf0 n ω)).trans hK

end
end LeanFormalizations.Gilbreath
