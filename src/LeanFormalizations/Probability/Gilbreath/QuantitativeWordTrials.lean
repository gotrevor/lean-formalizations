/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.WordTrials

/-!
# The probability budget for growing word trials

Fixed-word recurrence does not justify tests whose lengths grow with a wake.
Here the word may vary between deterministic disjoint blocks. Its exact
conditional probability is the product of its atom masses, even when the
opportunity is selected using the entire past. Lévy's lemma then charges that
probability budget, rather than merely counting opportunities.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- The next inputs, starting strictly after `n`, match the prescribed word. -/
def wordMatch {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) : List ℕ → Set Ω
  | [] => Set.univ
  | r :: w => {ω | X (n + 1) ω = r} ∩ wordMatch X (n + 1) w

/-- The exact i.i.d. probability cost of prescribing a finite word. -/
def wordProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ) : List ℕ → ℝ
  | [] => 1
  | r :: w => μ.real {ω | X 0 ω = r} * wordProbability μ X w

theorem wordProbability_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℕ) (w : List ℕ) :
    0 ≤ wordProbability μ X w := by
  induction w with
  | nil => exact zero_le_one
  | cons r w ih => exact mul_nonneg (measureReal_nonneg) ih

/-- A word match is known by the end of its block. -/
theorem measurableSet_wordMatch_natural {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (n : ℕ) (w : List ℕ) :
    MeasurableSet[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
      (n + w.length)] (wordMatch X n w) := by
  induction w generalizing n with
  | nil => exact MeasurableSet.univ
  | cons r w ih =>
      apply MeasurableSet.inter
      · apply (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)).mono
          (show n + 1 ≤ n + (r :: w).length by simp)
        exact (Filtration.stronglyAdapted_natural
          (fun i ↦ (hX i).stronglyMeasurable) (n + 1)).measurable (measurableSet_singleton r)
      · convert ih (n + 1) using 1 <;> congr 1 <;> simp only [List.length_cons] <;> omega

/-- Matching the word realizes its counterfactual output in the actual triangle. -/
theorem wordRunOutput_eq_diag_of_wordMatch {Ω : Type*} (X : ℕ → Ω → ℕ)
    (ω : Ω) (n : ℕ) (w : List ℕ) (h : ω ∈ wordMatch X n w) :
    wordRunOutput (fun j ↦ X j ω) n w = diag (fun j ↦ X j ω) (n + w.length) := by
  induction w generalizing n with
  | nil => simpa using wordRunOutput_nil (fun j ↦ X j ω) n
  | cons r w ih =>
      rw [wordRunOutput_cons_of_eq (fun j ↦ X j ω) n r w h.1, ih (n + 1) h.2]
      congr 1
      simp only [List.length_cons]
      omega

/-- Exact conditional word cost on a past-measurable opportunity. There is no
uniform bound on word length and no lower bound on its atom masses. -/
theorem condExp_predictable_inter_word
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (n : ℕ) (w : List ℕ) (A : Set Ω)
    (hA : MeasurableSet[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] A) :
    μ[(A ∩ wordMatch X n w).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] =ᵐ[μ]
      fun ω ↦ wordProbability μ X w * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  induction w generalizing n A with
  | nil =>
      simp only [wordMatch, Set.inter_univ, wordProbability, one_mul]
      exact (condExp_of_stronglyMeasurable (ℱ.le n)
        (stronglyMeasurable_one.indicator hA)
        ((integrable_const 1).indicator ((ℱ.le n) _ hA))).eventuallyEq
  | cons r w ih =>
      let B := A ∩ {ω | X (n + 1) ω = r}
      have hB : MeasurableSet[ℱ (n + 1)] B :=
        ((ℱ.mono n.le_succ) _ hA).inter
          ((Filtration.stronglyAdapted_natural
            (fun i ↦ (hX i).stronglyMeasurable) (n + 1)).measurable
            (measurableSet_singleton r))
      have hi := ih (n + 1) B hB
      have ht := condExp_condExp_of_le (μ := μ) (ℱ.mono n.le_succ) (ℱ.le (n + 1))
        (f := (B ∩ wordMatch X (n + 1) w).indicator (fun _ ↦ (1 : ℝ)))
      have hc := condExp_congr_ae (m := ℱ n) hi
      have hs := condExp_smul (μ := μ) (wordProbability μ X w)
        (B.indicator (fun _ ↦ (1 : ℝ))) (ℱ n)
      have ha := condExp_predictable_inter_atom μ X hX hindep hident n r A hA
      have he : A ∩ wordMatch X n (r :: w) = B ∩ wordMatch X (n + 1) w := by
        simp only [wordMatch, B, Set.inter_assoc]
      rw [he]
      filter_upwards [ht, hc, hs, ha] with ω htω hcω hsω haω
      change _ = wordProbability μ X (r :: w) * _
      rw [← htω, hcω]
      change μ[wordProbability μ X w • B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω = _
      rw [hsω]
      change wordProbability μ X w * μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω = _
      rw [haω, wordProbability]
      ring

/-- Unconditional word probabilities, also valid for overlapping trial blocks. -/
theorem measureReal_wordMatch
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (n : ℕ) (w : List ℕ) :
    μ.real (wordMatch X n w) = wordProbability μ X w := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  have hm := (ℱ.le (n + w.length)) _ (measurableSet_wordMatch_natural X hX n w)
  have hc := condExp_predictable_inter_word μ X hX hindep hident n w Set.univ
    (@MeasurableSet.univ Ω (ℱ n))
  simp only [Set.univ_inter, Set.indicator_univ, mul_one] at hc
  calc
    μ.real (wordMatch X n w) = ∫ ω, (wordMatch X n w).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator_const 1 hm, smul_eq_mul, mul_one]
    _ = ∫ ω, μ[(wordMatch X n w).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ∂μ :=
      (integral_condExp (ℱ.le n)).symm
    _ = ∫ _ω, wordProbability μ X w ∂μ := integral_congr_ae hc
    _ = wordProbability μ X w := by simp

/-- A summable word budget gives only finitely many matches, even if the
deterministic trial blocks overlap. No opportunity-selection argument can
recover infinitely many successes from this prescribed schedule. -/
theorem ae_eventually_not_wordMatch_of_summable_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (t : ℕ → ℕ) (w : ℕ → List ℕ)
    (hs : Summable (fun n ↦ wordProbability μ X (w n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ wordMatch X (t n) (w n) := by
  apply ae_eventually_notMem
  have he : ∀ n, μ (wordMatch X (t n) (w n)) = ENNReal.ofReal (wordProbability μ X (w n)) := by
    intro n
    rw [← measureReal_wordMatch μ X hX hindep hident (t n) (w n)]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  simp_rw [he]
  exact hs.tsum_ofReal_ne_top

theorem wordProbability_replicate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℕ) (r k : ℕ) :
    wordProbability μ X (List.replicate k r) = (μ.real {ω | X 0 ω = r}) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wordProbability, ih, pow_succ, mul_comm]

/-- **Growing zero/atom-run barrier.** If an atom has mass less than one,
prescribing at least `n` copies on trial `n` succeeds only finitely often,
regardless of the deterministic start times (overlap is allowed). In
particular, a dyadically growing all-zero echo continuation cannot be
justified by positive atom mass and infinitely many scheduled trials. -/
theorem ae_eventually_not_long_constant_word
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr : μ.real {ω | X 0 ω = r} < 1)
    (t k : ℕ → ℕ) (hk : ∀ n, n ≤ k n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ wordMatch X (t n) (List.replicate (k n) r) := by
  apply ae_eventually_not_wordMatch_of_summable_probability μ X hX hindep hident
  simp_rw [wordProbability_replicate]
  exact (summable_geometric_of_lt_one measureReal_nonneg hr).of_nonneg_of_le
    (fun n ↦ pow_nonneg measureReal_nonneg _) (fun n ↦
      pow_le_pow_of_le_one measureReal_nonneg hr.le (hk n))

/-- In particular, the zero continuations of dyadically growing echo tests
have summable total probability. The start times need not be disjoint. -/
theorem ae_eventually_not_dyadic_zero_word
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hzero : μ.real {ω | X 0 ω = 0} < 1) (t : ℕ → ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ω ∉ wordMatch X (t n) (List.replicate (2 ^ n) 0) :=
  ae_eventually_not_long_constant_word μ X hX hindep hident 0 hzero t
    (fun n ↦ 2 ^ n) (fun n ↦ (Nat.lt_two_pow_self (n := n)).le)

/-- The invalid extension of fixed-word recurrence: positive probability for
each word would suffice on every disjoint growing-word schedule, with no
condition on the sum of those probabilities. -/
def UnweightedGrowingWordRecurrence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℕ) : Prop :=
  ∀ (t : ℕ → ℕ) (w : ℕ → List ℕ), StrictMono t →
    (∀ n, t n + (w n).length ≤ t (n + 1)) →
    (∀ n, 0 < wordProbability μ X (w n)) →
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ wordMatch X (t n) (w n)

/-- **Signpost:** whenever one atom has mass strictly between zero and one,
positive word probabilities alone cannot justify growing-word recurrence.
The witness prescribes `n` copies on the disjoint blocks starting at `n²`. -/
theorem not_unweightedGrowingWordRecurrence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr0 : 0 < μ.real {ω | X 0 ω = r})
    (hr1 : μ.real {ω | X 0 ω = r} < 1) :
    ¬ UnweightedGrowingWordRecurrence μ X := by
  intro h
  have hyes := h (fun n ↦ n * n) (fun n ↦ List.replicate n r)
    (strictMono_nat_of_lt_succ (fun n ↦ by nlinarith))
    (fun n ↦ by simp only [List.length_replicate]; nlinarith)
    (fun n ↦ by rw [wordProbability_replicate]; exact pow_pos hr0 n)
  have hno := ae_eventually_not_long_constant_word μ X hX hindep hident r hr1
    (fun n ↦ n * n) id (fun _ ↦ le_rfl)
  obtain ⟨ω, hy, hn⟩ := (hyes.and hno).exists
  exact (Filter.not_frequently.mpr hn) hy

/-- **Quantitative growing-word trials.** The words may change with the block
index and have unbounded lengths. Opportunities may depend on the observed
past. Successful trials occur infinitely often exactly when their predictable
probability costs have divergent sum. Blocks must be disjoint; this theorem
does not silently treat overlapping long words as independent trials. -/
theorem ae_frequently_disjoint_wordMatch_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (t : ℕ → ℕ) (ht : Monotone t) (w : ℕ → List ℕ)
    (hgap : ∀ n, t n + (w n).length ≤ t (n + 1))
    (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet[Filtration.natural X
      (fun i ↦ (hX i).stronglyMeasurable) (t n)] (A n)) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, ω ∈ A n ∩ wordMatch X (t n) (w n)) ↔
      ¬Summable (fun n ↦ wordProbability μ X (w n) *
        (A n).indicator (fun _ ↦ (1 : ℝ)) ω) := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  let 𝒢 : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun n ↦ ℱ (t n), fun _ _ h ↦ ℱ.mono (ht h), fun n ↦ ℱ.le (t n)⟩
  let s : ℕ → Set Ω
    | 0 => ∅
    | n + 1 => A n ∩ wordMatch X (t n) (w n)
  have hs : ∀ n, MeasurableSet[𝒢 n] (s n) := by
    intro n
    cases n with
    | zero => exact @MeasurableSet.empty Ω (𝒢 0)
    | succ n =>
        exact ((ℱ.mono (ht n.le_succ)) _ (hA n)).inter
          ((ℱ.mono (hgap n)) _ (measurableSet_wordMatch_natural X hX (t n) (w n)))
  have hc : ∀ᵐ ω ∂μ, ∀ n,
      μ[(s (n + 1)).indicator (fun _ ↦ (1 : ℝ)) | 𝒢 n] ω =
        wordProbability μ X (w n) * (A n).indicator (fun _ ↦ (1 : ℝ)) ω :=
    ae_all_iff.2 fun n ↦ condExp_predictable_inter_word μ X hX hindep hident
      (t n) (w n) (A n) (hA n)
  filter_upwards [ae_mem_limsup_atTop_iff μ hs, hc] with ω hl hcω
  have hshift : (∃ᶠ n in atTop, ω ∈ A n ∩ wordMatch X (t n) (w n)) ↔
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
  rw [hshift, hl, not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n ↦
    mul_nonneg (wordProbability_nonneg μ X (w n)) (by
      by_cases h : ω ∈ A n <;> simp [h]))]
  have he : (fun N ↦ ∑ n ∈ Finset.range N,
      μ[(s (n + 1)).indicator (1 : Ω → ℝ) | 𝒢 n] ω) =
      (fun N ↦ ∑ n ∈ Finset.range N, wordProbability μ X (w n) *
        (A n).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    funext N
    exact Finset.sum_congr rfl fun n _ ↦ hcω n
  rw [he]

/-- Positive control: a single fixed positive-probability word still recurs
on any deterministic disjoint block schedule. Growing-word rarity does not
contradict the established fixed-word recurrence mechanism. -/
theorem ae_frequently_fixed_word_on_disjoint_blocks
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (t : ℕ → ℕ) (ht : Monotone t) (w : List ℕ)
    (hw : 0 < wordProbability μ X w)
    (hgap : ∀ n, t n + w.length ≤ t (n + 1)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ wordMatch X (t n) w := by
  filter_upwards [ae_frequently_disjoint_wordMatch_iff μ X hX hindep hident
    t ht (fun _ ↦ w) hgap (fun _ ↦ Set.univ)
    (fun n ↦ @MeasurableSet.univ Ω
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) (t n)))] with ω hω
  simpa only [Set.univ_inter, Set.indicator_univ, mul_one, summable_const_iff,
    ne_of_gt hw, not_false_eq_true, iff_true] using hω

/-- Growing words force actual diagonal escapes when their counterfactual
escape opportunities have nonsummable probability cost. This is a usable
extension of fixed-word trials, with its quantitative obligation explicit. -/
theorem ae_diag_escapes_of_disjoint_word_budget
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (t : ℕ → ℕ) (ht : StrictMono t) (w : ℕ → List ℕ)
    (hgap : ∀ n, t n + (w n).length ≤ t (n + 1)) :
    ∀ᵐ ω ∂μ,
      (¬Summable (fun n ↦ wordProbability μ X (w n) *
        {ω | 2 ≤ wordRunOutput (fun j ↦ X j ω) (t n) (w n)}.indicator
          (fun _ ↦ (1 : ℝ)) ω)) →
      ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  let A : ℕ → Set Ω := fun n ↦
    {ω | 2 ≤ wordRunOutput (fun j ↦ X j ω) (t n) (w n)}
  have hA : ∀ n, MeasurableSet[Filtration.natural X
      (fun i ↦ (hX i).stronglyMeasurable) (t n)] (A n) := by
    intro n
    exact stronglyMeasurable_const.measurableSet_le
      (stronglyMeasurable_prefixFunctional_natural X hX (t n)
        (fun a ↦ wordRunOutput a (t n) (w n))
        (fun a b h ↦ wordRunOutput_congr a b (t n) (w n) h))
  filter_upwards [ae_frequently_disjoint_wordMatch_iff μ X hX hindep hident
    t ht.monotone w hgap A hA] with ω hω
  intro hbudget
  have hf := hω.2 hbudget
  apply frequently_atTop.2
  intro N
  obtain ⟨n, hn, he, hm⟩ := frequently_atTop.1 hf N
  refine ⟨t n + (w n).length, le_trans hn (le_trans (ht.id_le n) (Nat.le_add_right ..)), ?_⟩
  change 2 ≤ wordRunOutput (fun j ↦ X j ω) (t n) (w n) at he
  rw [wordRunOutput_eq_diag_of_wordMatch X ω (t n) (w n) hm] at he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end
end LeanFormalizations.Gilbreath
