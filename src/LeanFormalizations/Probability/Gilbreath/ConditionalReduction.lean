/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.Reduction

/-!
# Conditional heavy tails without independence

The transfer interface for continued fractions: deterministic conditional tail bounds extend
to any past-measurable threshold. Applied to the antidiagonal, Lévy's conditional
Borel–Cantelli lemma gives the same failure-localized reduction as for independent inputs.
No stationarity, identical distributions, or independence is assumed.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- Uniform conditional lower bounds for the next input's tail, given the observed past.
Positivity of `c` is a separate hypothesis of the escape theorem. -/
def ConditionalTailLowerBound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (c : ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → ∀ᵐ ω ∂μ,
    c / k ≤ μ[({ω | k ≤ X (n + 1) ω}).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω

/-- A lower bound on intersections with all past events gives a conditional probability
lower bound. This converts a measure-theoretic bounded-distortion statement to the interface
used below, without choosing versions of conditional probabilities on individual cylinders. -/
theorem condExp_indicator_lowerBound_of_inter_measure
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (B : Set Ω) (hB : MeasurableSet[mΩ] B) (p : ℝ)
    (hbound : ∀ A, MeasurableSet[m] A → p * μ.real A ≤ μ.real (A ∩ B)) :
    ∀ᵐ ω ∂μ, p ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setIntegral_le (integrable_const p)
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
  intro A hA _
  rw [← setIntegral_trim hm stronglyMeasurable_const hA,
    ← setIntegral_trim hm stronglyMeasurable_condExp hA,
    setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hB) hA,
    setIntegral_indicator hB]
  simpa [smul_eq_mul, mul_comm] using hbound A hA

/-- Intersecting a future event with a past-measurable opportunity preserves its conditional
lower bound, multiplied by the opportunity's indicator. -/
theorem condExp_predictable_inter_lowerBound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (A B : Set Ω)
    (hA : MeasurableSet[m] A) (hB : MeasurableSet[mΩ] B) (p : ℝ)
    (hBbound : ∀ᵐ ω ∂μ, p ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω) :
    ∀ᵐ ω ∂μ, p * A.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
  have hpull := condExp_indicator ((integrable_const (1 : ℝ) (μ := μ)).indicator hB) hA
  have he : A.indicator (B.indicator (fun _ ↦ (1 : ℝ))) =
      (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  rw [he] at hpull
  filter_upwards [hpull, hBbound] with ω hp hb
  rw [hp]
  by_cases ha : ω ∈ A <;> simp [ha, hb]

/-- Deterministic conditional tail estimates can be evaluated at a random measurable
threshold. This is the countable-fiber step needed for both CF and other dependent inputs. -/
theorem condExp_tail_at_measurable_threshold
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (S Y : Ω → ℕ)
    (hS : Measurable[m] S) (hY : Measurable[mΩ] Y) (b : ℕ → ℝ)
    (htail : ∀ k, ∀ᵐ ω ∂μ,
      b k ≤ μ[({ω | k ≤ Y ω}).indicator (fun _ ↦ (1 : ℝ)) | m] ω) :
    ∀ᵐ ω ∂μ, b (S ω) ≤
      μ[({ω | S ω ≤ Y ω}).indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
  let E : Set Ω := {ω | S ω ≤ Y ω}
  have hE : MeasurableSet[mΩ] E := measurableSet_le (hS.mono hm le_rfl) hY
  have hfiber : ∀ k, ∀ᵐ ω ∂μ, S ω = k →
      b k ≤ μ[E.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by
    intro k
    let A : Set Ω := {ω | S ω = k}
    let B : Set Ω := {ω | k ≤ Y ω}
    have hA : MeasurableSet[m] A := hS (measurableSet_singleton k)
    have hB : MeasurableSet[mΩ] B := measurableSet_le measurable_const hY
    have hsub : A ∩ B ⊆ E := by
      rintro ω ⟨hAk, hBk⟩
      change S ω ≤ Y ω
      change S ω = k at hAk
      simpa only [hAk] using (show k ≤ Y ω from hBk)
    have hl := condExp_predictable_inter_lowerBound (mΩ := mΩ) μ hm A B hA hB
      (b k) (htail k)
    have hmono := condExp_mono (m := m) (μ := μ)
      ((integrable_const (1 : ℝ)).indicator ((hm A hA).inter hB))
      ((integrable_const (1 : ℝ)).indicator hE)
      (Eventually.of_forall (Set.indicator_le_indicator_of_subset hsub
        (fun _ ↦ zero_le_one : 0 ≤ fun _ : Ω ↦ (1 : ℝ))))
    filter_upwards [hl, hmono] with ω hlω hmω hk
    calc
      b k = b k * A.indicator (fun _ ↦ (1 : ℝ)) ω := by simp [A, hk]
      _ ≤ μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | m] ω := hlω
      _ ≤ μ[E.indicator (fun _ ↦ (1 : ℝ)) | m] ω := hmω
  filter_upwards [ae_all_iff.2 hfiber] with ω hω
  exact hω (S ω) rfl

/-- The conditional-tail hypothesis yields the adaptive spike probability bound. -/
theorem condExp_spikeEvent_lowerBound_of_conditionalTail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (c : ℝ)
    (htail : ConditionalTailLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X c) (n : ℕ) :
    ∀ᵐ ω ∂μ, c / (antidiagProcess X n ω + 2) ≤
      μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] ω := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  have hS := (stronglyMeasurable_antidiagProcess_natural X hX n).measurable
  have hbound : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      (if 2 ≤ k then c / k else 0) ≤
        μ[({ω | k ≤ X (n + 1) ω}).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω := by
    intro k
    by_cases hk : 2 ≤ k
    · simpa [hk] using htail n k (by omega)
    · simp only [ite_eq_right hk]
      exact condExp_nonneg (m := ℱ n)
        (μ := μ) (f := ({ω | k ≤ X (n + 1) ω}).indicator (fun _ ↦ (1 : ℝ)))
        (Eventually.of_forall (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
  have h := condExp_tail_at_measurable_threshold μ (ℱ.le n)
    (fun ω ↦ antidiagProcess X n ω + 2) (X (n + 1))
    (hS.add measurable_const) (hX (n + 1))
    (fun k ↦ if 2 ≤ k then c / k else 0) hbound
  simpa [spikeEvent, Nat.cast_add, Nat.cast_ofNat] using h

/-- **Failure-localized reduction for dependent inputs.**  It is enough for the reciprocal
antidiagonal series to diverge on paths where the diagonal does *not* already escape infinitely
often.  This localization avoids demanding reciprocal mass on wake-heavy paths where T1 has
already succeeded. -/
theorem conditionalTail_diag_escapes_of_not_summable_antidiag_on_noEscape
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (c : ℝ) (hc : 0 < c)
    (htail : ConditionalTailLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X c)
    (hrecip : ∀ᵐ ω ∂μ,
      (¬∃ᶠ i in atTop, diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ)) →
        ¬Summable (fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2))) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop,
      diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  let hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural X hXs
  let s : ℕ → Set Ω := shiftedSpikeEvent X
  have hs : ∀ n, MeasurableSet[ℱ n] (s n) := by
    intro n
    simpa [ℱ, hXs, s] using measurableSet_shiftedSpikeEvent_natural X hX n
  have hlevy : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop ↔
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        (μ[(s (k + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ k]) ω) atTop atTop :=
    ae_mem_limsup_atTop_iff μ hs
  have hcond : ∀ᵐ ω ∂μ, ∀ n,
      c / (antidiagProcess X n ω + 2) ≤
        μ[(s (n + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω :=
    ae_all_iff.2 fun n ↦ by
      simpa [s, shiftedSpikeEvent, ℱ, hXs] using
        condExp_spikeEvent_lowerBound_of_conditionalTail μ X hX c htail n
  have hpredictable : ∀ᵐ ω ∂μ,
      ¬Summable (fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2)) →
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          (μ[(s (k + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ k]) ω) atTop atTop := by
    filter_upwards [hcond] with ω hcondω
    intro hrecipω
    let q : ℕ → ℝ := fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2)
    have hq_nonneg : ∀ n, 0 ≤ q n := fun n ↦ by
      simp only [q]
      positivity
    have hq : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, q k) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hq_nonneg).1 (by
        simpa [q] using hrecipω)
    have hcq : Tendsto (fun N ↦ c * ∑ k ∈ Finset.range N, q k) atTop atTop :=
      Tendsto.const_mul_atTop hc hq
    apply tendsto_atTop_mono (fun N ↦ ?_) hcq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simpa only [q, div_eq_mul_inv, one_mul] using hcondω k
  filter_upwards [hlevy, hpredictable, hrecip] with ω hlevyω hpredictableω hrecipω
  by_contra hnoEscape
  have hlimsupω : ω ∈ limsup s atTop :=
    hlevyω.2 (hpredictableω (hrecipω hnoEscape))
  have hfreq : ∃ᶠ n in atTop, ω ∈ s n :=
    mem_limsup_iff_frequently_mem.1 hlimsupω
  have hfreqEscape : ∃ᶠ n in atTop, ω ∈ escapeEvent X n :=
    hfreq.mono fun n hn ↦ shiftedSpikeEvent_subset_escapeEvent X n hn
  exact hnoEscape (by simpa only [escapeEvent, Set.mem_ofPred_eq] using hfreqEscape)

end
end LeanFormalizations.Gilbreath
