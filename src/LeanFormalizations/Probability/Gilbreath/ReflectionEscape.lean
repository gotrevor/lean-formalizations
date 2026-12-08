/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.SpatialEscape
import LeanFormalizations.Probability.Gilbreath.ReciprocalDivergence
import Mathlib.Analysis.PSeries

/-!
# Reflection of the finite input triangle

Reversing a finite input prefix interchanges its two triangle boundaries.
For i.i.d. inputs the antidiagonal sum therefore has exactly the law of the
cumulative diagonal sum. This identity uses the entire finite joint law.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- Reverse the indices through `n`, fixing all later indices. -/
def reflectIndex (n k : ℕ) : ℕ := if k ≤ n then n - k else k

theorem reflectIndex_involutive (n : ℕ) : Function.Involutive (reflectIndex n) := by
  intro k
  unfold reflectIndex
  split_ifs <;> omega

/-- Reflection reverses each row of the finite triangle. -/
theorem row_reflectIndex (a : ℕ → ℕ) (n i j : ℕ) (h : i + j ≤ n) :
    row (fun k ↦ a (reflectIndex n k)) i j = row a i (n - (i + j)) := by
  induction i generalizing j with
  | zero => simp [reflectIndex, show j ≤ n by omega]
  | succ i ih =>
      rw [row_succ, ih j (by omega), ih (j + 1) (by omega), row_succ]
      have h₁ : n - (i + j) = n - (i + 1 + j) + 1 := by omega
      have h₂ : n - (i + (j + 1)) = n - (i + 1 + j) := by omega
      rw [h₁, h₂, Nat.dist_comm]

/-- The sum of the reflected left boundary is the original antidiagonal sum. -/
theorem sum_diag_reflectIndex (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (n + 1), diag (fun k ↦ a (reflectIndex n k)) i) = antidiag a n := by
  apply sum_congr rfl
  intro i hi
  simpa [diag] using row_reflectIndex a n i 0 (by simpa using mem_range.1 hi)

noncomputable section

/-- A finite reflection preserves the complete i.i.d. sequence law. -/
theorem identDistrib_reflect_sequence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) (n : ℕ) :
    IdentDistrib (fun ω i ↦ X (reflectIndex n i) ω) (fun ω i ↦ X i ω) μ μ := by
  exact IdentDistrib.pi (fun i ↦ (hident (reflectIndex n i)).trans (hident i).symm)
    (hindep.precomp (reflectIndex_involutive n).injective) hindep

/-- **Reflection identity in law.** The antidiagonal mass at time `n` has the
same distribution as the sum of the first `n+1` diagonal entries. -/
theorem identDistrib_antidiag_sum_diag
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) (n : ℕ) :
    IdentDistrib (antidiagProcess X n)
      (fun ω ↦ ∑ i ∈ range (n + 1), diag (fun k ↦ X k ω) i) μ μ := by
  have hm : Measurable (fun a : ℕ → ℕ ↦ ∑ i ∈ range (n + 1), diag a i) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_row i 0)
  have h := (identDistrib_reflect_sequence μ X hindep hident n).comp hm
  convert h using 1
  · funext ω
    exact (sum_diag_reflectIndex (fun k ↦ X k ω) n).symm
  · rfl

/-- An eventually binary diagonal has cumulative mass at most `n+1+C`, with
one finite path-dependent constant `C` valid for every `n`. -/
theorem exists_sum_diag_le_of_eventually_binary (a : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, diag a n ≤ 1) :
    ∃ C : ℕ, ∀ n, (∑ i ∈ range (n + 1), diag a i) ≤ n + 1 + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨∑ i ∈ range N, diag a i, fun n ↦ ?_⟩
  have hb : ∀ m, (∑ i ∈ range m, diag a i) ≤ m + ∑ i ∈ range N, diag a i := by
    intro m
    by_cases hm : m ≤ N
    · exact (sum_le_sum_of_subset_of_nonneg (range_mono hm) (by intros; omega)).trans
        (Nat.le_add_left _ _)
    · induction m with
      | zero => simp
      | succ m ih =>
          rw [sum_range_succ]
          by_cases hmN : m ≤ N
          · have hmN' : m = N := by omega
            subst m
            have := hN N le_rfl
            omega
          · have := ih hmN
            have := hN m (by omega)
            omega
  exact hb (n + 1)

/-- If eventual binary behavior had full probability, reflection would make
superlinear antidiagonal mass have vanishing probability. No moment assumption
on the input or the exceptional initial diagonal segment is required. -/
theorem tendsto_antidiag_large_probability_zero_of_ae_binary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0) :
    Tendsto (fun n ↦ μ.real {ω | 2 * n + 2 < antidiagProcess X n ω})
      atTop (nhds 0) := by
  let D : ℕ → Ω → ℕ := fun n ω ↦ ∑ i ∈ range (n + 1), diag (fun k ↦ X k ω) i
  have hm : ∀ n, Measurable (D n) := fun n ↦
    Finset.measurable_sum _ (fun i _ ↦ (measurable_row i 0).comp (Measurable.of_eval hX))
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := μ) (A := ∅) MeasurableSet.empty
    (fun n ↦ measurableSet_lt measurable_const (hm n)) (by
      filter_upwards [hbin] with ω hω
      obtain ⟨C, hC⟩ := exists_sum_diag_le_of_eventually_binary (fun k ↦ X k ω) hω
      filter_upwards [eventually_ge_atTop C] with n hn
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have := hC n
      change D n ω ≤ 2 * n + 2
      dsimp [D]
      omega)
  have ht' : Tendsto (fun n ↦ μ {ω | 2 * n + 2 < D n ω}) atTop (nhds 0) := by
    simpa using ht
  have he (n : ℕ) : μ {ω | 2 * n + 2 < antidiagProcess X n ω} =
      μ {ω | 2 * n + 2 < D n ω} :=
    (identDistrib_antidiag_sum_diag μ X hindep hident n).measure_mem_eq
      (measurableSet_lt measurable_const measurable_id)
  simp_rw [measureReal_def, he]
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht'

/-- **Reciprocal divergence under almost-sure failure.** Reflection and the
marginal divergence lemma force a divergent reciprocal antidiagonal series if
the i.i.d. diagonal is eventually binary almost surely. -/
theorem ae_not_summable_antidiag_of_ae_binary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0) :
    ∀ᵐ ω ∂μ, ¬Summable (fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2)) := by
  let w : ℕ → ℝ := fun n ↦ (1 : ℝ) / (2 * n + 4)
  have hw : ¬Summable w := by
    intro hs
    have hh : Summable (fun n : ℕ ↦ (1 : ℝ) / (n + 2)) := by
      convert hs.mul_left 2 using 1
      funext n
      dsimp [w]
      field_simp
      <;> ring
    apply Real.not_summable_one_div_natCast
    exact (summable_nat_add_iff 2).1 (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hh)
  refine ae_not_summable_of_vanishing_lowerTail μ
    (fun n ω ↦ (1 : ℝ) / (antidiagProcess X n ω + 2)) ?_ ?_
    w (fun n ↦ by dsimp [w]; positivity) hw ?_
  · intro n
    have hm := (stronglyMeasurable_antidiagProcess_natural X hX n).mono
      ((Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)).le n)
    exact (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (1 : ℝ) / (k + 2))).comp
      hm.measurable
  · intro n ω
    positivity
  · have he (n : ℕ) : {ω | (1 : ℝ) / (antidiagProcess X n ω + 2) < w n} =
        {ω | 2 * n + 2 < antidiagProcess X n ω} := by
      ext ω
      dsimp [w]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast
      simp only [one_mul]
      constructor <;> intro h <;> norm_cast at * <;> omega
    simp_rw [he]
    exact tendsto_antidiag_large_probability_zero_of_ae_binary μ X hX hindep hident hbin

/-- **Heavy-tail escape via reflection.** The spatial zero-one law reduces
positive failure probability to almost-sure failure. Reflection then forces
reciprocal divergence, and the conditional spike criterion contradicts failure. -/
theorem heavyTail_diag_escapes_by_reflection
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω}) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  obtain ⟨r, s, hrs, hr, hs⟩ := heavyTail_has_two_atoms μ (X 0) c hc htail
  rcases measure_binaryColumnEvent_zero_or_one μ X hX hindep hident r s
    (Nat.ne_of_lt hrs) hr hs with hz | ho
  · have hnot : ∀ᵐ ω ∂μ, ω ∉ binaryColumnEvent X 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    exact hnot.mono fun ω hω ↦ (not_mem_binaryColumnEvent_zero_iff X ω).1 hω
  · have hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0 :=
      (mem_ae_iff_prob_eq_one (measurableSet_binaryColumnEvent X hX 0)).2 ho
    exact heavyTail_diag_escapes_of_not_summable_antidiag μ X hX hindep hident c hc htail
      (ae_not_summable_antidiag_of_ae_binary μ X hX hindep hident hbin)

end
end LeanFormalizations.Gilbreath
