/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.QuantitativeWordTrials

/-!
# Probability budgets for robust families of future words

A growing echo test need not prescribe one future word.  A finite family of
equal-length words gives pairwise disjoint cylinder events, so the conditional
probability of all currently successful continuations is the sum of their word
probabilities.  This retains the probability gained by robustness instead of
charging the cost of one arbitrarily chosen word.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- A past-dependent selection of equal-length future word cylinders. -/
def selectedWordMatch {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ)
    (W : Finset (List ℕ)) (A : List ℕ → Set Ω) : Set Ω :=
  ⋃ w ∈ W, A w ∩ wordMatch X n w

/-- The predictable probability cost of a selected finite word family. -/
def selectedWordCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ) (W : Finset (List ℕ))
    (A : List ℕ → Set Ω) (ω : Ω) : ℝ :=
  ∑ w ∈ W, wordProbability μ X w * (A w).indicator (fun _ ↦ (1 : ℝ)) ω

/-- A realization cannot match two distinct words of the same length. -/
theorem eq_of_mem_wordMatch_of_length_eq {Ω : Type*} (X : ℕ → Ω → ℕ)
    (ω : Ω) (n : ℕ) {u v : List ℕ}
    (hu : ω ∈ wordMatch X n u) (hv : ω ∈ wordMatch X n v)
    (hlen : u.length = v.length) : u = v := by
  induction u generalizing n v with
  | nil =>
      cases v with
      | nil => rfl
      | cons s v => simp at hlen
  | cons r u ih =>
      cases v with
      | nil => simp at hlen
      | cons s v =>
          have hrs : r = s := by
            exact hu.1.symm.trans hv.1
          subst s
          congr 1
          apply ih (n + 1) hu.2 hv.2
          simpa using hlen

/-- A selected family event is known by the common end of its word block. -/
theorem measurableSet_selectedWordMatch_natural
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ)
    (hX : ∀ n, Measurable (X n)) (n L : ℕ) (W : Finset (List ℕ))
    (hlen : ∀ w ∈ W, w.length = L) (A : List ℕ → Set Ω)
    (hA : ∀ w ∈ W,
      MeasurableSet[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] (A w)) :
    MeasurableSet[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) (n + L)]
      (selectedWordMatch X n W A) := by
  apply Finset.measurableSet_biUnion W
  intro w hw
  apply MeasurableSet.inter
  · exact (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)).mono
      (Nat.le_add_right n L) _ (hA w hw)
  · convert measurableSet_wordMatch_natural X hX n w using 1 <;> rw [hlen w hw]

/-- Equal-length word cylinders are disjoint, so their selected-union indicator
is exactly the sum of the individual selected-cylinder indicators. -/
theorem indicator_selectedWordMatch_eq_sum {Ω : Type*} (X : ℕ → Ω → ℕ)
    (n L : ℕ) (W : Finset (List ℕ)) (hlen : ∀ w ∈ W, w.length = L)
    (A : List ℕ → Set Ω) :
    (selectedWordMatch X n W A).indicator (fun _ ↦ (1 : ℝ)) =
      ∑ w ∈ W, (A w ∩ wordMatch X n w).indicator (fun _ ↦ (1 : ℝ)) := by
  classical
  funext ω
  simp only [Finset.sum_apply]
  by_cases hsel : ω ∈ selectedWordMatch X n W A
  · have hsel' := hsel
    simp only [selectedWordMatch, Set.mem_iUnion] at hsel'
    rcases hsel' with ⟨w, hwW, hw⟩
    rw [Set.indicator_of_mem hsel, Finset.sum_eq_single w]
    · rw [Set.indicator_of_mem hw]
    · intro v hvW hvw
      apply Set.indicator_of_notMem
      intro hv
      apply hvw
      exact eq_of_mem_wordMatch_of_length_eq X ω n hv.2 hw.2
        ((hlen v hvW).trans (hlen w hwW).symm)
    · exact fun hw' ↦ (hw' hwW).elim
  · rw [Set.indicator_of_notMem hsel]
    symm
    apply Finset.sum_eq_zero
    intro w hwW
    apply Set.indicator_of_notMem
    intro hw
    apply hsel
    simp only [selectedWordMatch, Set.mem_iUnion]
    exact ⟨w, ⟨hwW, hw⟩⟩

/-- Exact conditional cost of all currently selected words in a finite
equal-length family.  The selection events may depend on the whole observed
prefix; the future cylinders remain disjoint. -/
theorem condExp_predictable_selectedWordMatch
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (n L : ℕ) (W : Finset (List ℕ)) (hlen : ∀ w ∈ W, w.length = L)
    (A : List ℕ → Set Ω)
    (hA : ∀ w ∈ W,
      MeasurableSet[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] (A w)) :
    μ[(selectedWordMatch X n W A).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] =ᵐ[μ]
      selectedWordCost μ X W A := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  have hint : ∀ w ∈ W,
      Integrable ((A w ∩ wordMatch X n w).indicator (fun _ ↦ (1 : ℝ))) μ := by
    intro w hw
    apply (integrable_const 1).indicator
    exact ((ℱ.le n) _ (hA w hw)).inter
      ((ℱ.le (n + w.length)) _ (measurableSet_wordMatch_natural X hX n w))
  have hsum := condExp_finsetSum (μ := μ) hint (ℱ n)
  have hc : ∀ᵐ ω ∂μ, ∀ w ∈ W,
      μ[(A w ∩ wordMatch X n w).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω =
        wordProbability μ X w * (A w).indicator (fun _ ↦ (1 : ℝ)) ω :=
    W.eventually_all.2 fun w hw ↦
      condExp_predictable_inter_word μ X hX hindep hident n w (A w) (hA w hw)
  rw [indicator_selectedWordMatch_eq_sum X n L W hlen A]
  filter_upwards [hsum, hc] with ω hsumω hcω
  rw [hsumω]
  simp only [Finset.sum_apply, selectedWordCost]
  exact Finset.sum_congr rfl fun w hw ↦ hcω w hw

theorem selectedWordCost_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℕ) (W : Finset (List ℕ))
    (A : List ℕ → Set Ω) (ω : Ω) :
    0 ≤ selectedWordCost μ X W A ω := by
  apply Finset.sum_nonneg
  intro w hw
  exact mul_nonneg (wordProbability_nonneg μ X w) (by
    by_cases h : ω ∈ A w <;> simp [h])

/-- Quantitative recurrence for a robust family of future words.  The family
may grow with the deterministic block index, and each word has its own
past-measurable opportunity.  Successful selected cylinders recur exactly when
their aggregate predictable probability budget diverges. -/
theorem ae_frequently_disjoint_selectedWordMatch_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (t : ℕ → ℕ) (ht : Monotone t) (L : ℕ → ℕ)
    (W : ℕ → Finset (List ℕ))
    (hlen : ∀ n w, w ∈ W n → w.length = L n)
    (hgap : ∀ n, t n + L n ≤ t (n + 1))
    (A : ℕ → List ℕ → Set Ω)
    (hA : ∀ n w, w ∈ W n →
      MeasurableSet[Filtration.natural X
        (fun i ↦ (hX i).stronglyMeasurable) (t n)] (A n w)) :
    ∀ᵐ ω ∂μ,
      (∃ᶠ n in atTop, ω ∈ selectedWordMatch X (t n) (W n) (A n)) ↔
        ¬Summable (fun n ↦ selectedWordCost μ X (W n) (A n) ω) := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  let 𝒢 : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun n ↦ ℱ (t n), fun _ _ h ↦ ℱ.mono (ht h), fun n ↦ ℱ.le (t n)⟩
  let s : ℕ → Set Ω
    | 0 => ∅
    | n + 1 => selectedWordMatch X (t n) (W n) (A n)
  have hs : ∀ n, MeasurableSet[𝒢 n] (s n) := by
    intro n
    cases n with
    | zero => exact @MeasurableSet.empty Ω (𝒢 0)
    | succ n =>
        exact (ℱ.mono (hgap n)) _
          (measurableSet_selectedWordMatch_natural X hX (t n) (L n) (W n)
            (hlen n) (A n) (hA n))
  have hc : ∀ᵐ ω ∂μ, ∀ n,
      μ[(s (n + 1)).indicator (fun _ ↦ (1 : ℝ)) | 𝒢 n] ω =
        selectedWordCost μ X (W n) (A n) ω :=
    ae_all_iff.2 fun n ↦
      condExp_predictable_selectedWordMatch μ X hX hindep hident
        (t n) (L n) (W n) (hlen n) (A n) (hA n)
  filter_upwards [ae_mem_limsup_atTop_iff μ hs, hc] with ω hl hcω
  have hshift :
      (∃ᶠ n in atTop, ω ∈ selectedWordMatch X (t n) (W n) (A n)) ↔
        ω ∈ limsup s atTop := by
    rw [mem_limsup_iff_frequently_mem]
    constructor
    · intro hf
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, hh⟩ := frequently_atTop.1 hf N
      exact ⟨n + 1, by omega, hh⟩
    · intro hf
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, hh⟩ := frequently_atTop.1 hf (N + 1)
      cases n with
      | zero => omega
      | succ n => exact ⟨n, by omega, hh⟩
  rw [hshift, hl, not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n ↦ selectedWordCost_nonneg μ X (W n) (A n) ω)]
  have he :
      (fun N ↦ ∑ n ∈ Finset.range N,
        μ[(s (n + 1)).indicator (1 : Ω → ℝ) | 𝒢 n] ω) =
      (fun N ↦ ∑ n ∈ Finset.range N,
        selectedWordCost μ X (W n) (A n) ω) := by
    funext N
    exact Finset.sum_congr rfl fun n _ ↦ hcω n
  rw [he]

/-- The observed prefix is an escape opportunity for the future word `w`. -/
def escapeWordOpportunity {Ω : Type*} (X : ℕ → Ω → ℕ)
    (n : ℕ) (w : List ℕ) : Set Ω :=
  {ω | 2 ≤ wordRunOutput (fun j ↦ X j ω) n w}

/-- **Robust growing-word escape bridge.**  At each deterministic disjoint
block, sum the probabilities of every equal-length continuation which would
escape from the observed prefix.  Divergence of this aggregate budget forces
actual diagonal escapes infinitely often.  Thus a robust event may pay with
many future words even when every individual growing word is too expensive. -/
theorem ae_diag_escapes_of_disjoint_wordFamily_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (t : ℕ → ℕ) (ht : StrictMono t) (L : ℕ → ℕ)
    (W : ℕ → Finset (List ℕ))
    (hlen : ∀ n w, w ∈ W n → w.length = L n)
    (hgap : ∀ n, t n + L n ≤ t (n + 1)) :
    ∀ᵐ ω ∂μ,
      (¬Summable (fun n ↦ selectedWordCost μ X (W n)
        (fun w ↦ escapeWordOpportunity X (t n) w) ω)) →
      ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  let A : ℕ → List ℕ → Set Ω := fun n w ↦ escapeWordOpportunity X (t n) w
  have hA : ∀ n w, w ∈ W n →
      MeasurableSet[Filtration.natural X
        (fun i ↦ (hX i).stronglyMeasurable) (t n)] (A n w) := by
    intro n w hw
    exact stronglyMeasurable_const.measurableSet_le
      (stronglyMeasurable_prefixFunctional_natural X hX (t n)
        (fun a ↦ wordRunOutput a (t n) w)
        (fun a b h ↦ wordRunOutput_congr a b (t n) w h))
  filter_upwards [ae_frequently_disjoint_selectedWordMatch_iff μ X hX hindep hident
    t ht.monotone L W hlen hgap A hA] with ω hω
  intro hbudget
  have hf := hω.2 hbudget
  apply frequently_atTop.2
  intro N
  obtain ⟨n, hn, hsel⟩ := frequently_atTop.1 hf N
  have hsel' := hsel
  simp only [selectedWordMatch, Set.mem_iUnion] at hsel'
  rcases hsel' with ⟨w, hwW, he, hm⟩
  refine ⟨t n + L n,
    le_trans hn (le_trans (ht.id_le n) (Nat.le_add_right (t n) (L n))), ?_⟩
  change 2 ≤ wordRunOutput (fun j ↦ X j ω) (t n) w at he
  rw [wordRunOutput_eq_diag_of_wordMatch X ω (t n) w hm, hlen n w hwW] at he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end
end LeanFormalizations.Gilbreath
