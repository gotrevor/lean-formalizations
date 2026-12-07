/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CFZeroOne

/-!
# T2 by reflection

Transport of the reflection proof of T1 to continued fractions.

1. Zero-one law (`cf_failure_zero_or_one`): failure is null or full.
2. If failure were full, `∑_{i ≤ n} d i ≤ n + 1 + C(x)`, so
   `λ(∑_{i ≤ n} d i > 2n+2) → 0`; by CF reflection (`cf_measureReal_antidiag_gt_le`, factor
   `2`) also `λ(S n > 2n+2) → 0`.
3. Marginal divergence (`cf_ae_not_summable_of_vanishing_lowerTail`) then gives
   `∑ 1/(S n + 2) = ∞` a.e., and the exact Lévy criterion (via
   `cf_diag_escapes_of_reciprocal_via_unsafeMass`) gives escape a.e.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter Topology Finset

noncomputable section

/-- An eventually-`≤ 1` diagonal has cumulative mass at most `n + 1 + C`. -/
theorem exists_sum_diag_le_of_eventually_le_one (a : ℕ → ℕ)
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

/-- Under almost-sure failure, superlinear antidiagonal mass has vanishing probability. -/
theorem cf_tendsto_antidiag_large_zero (hF : ∀ᵐ x ∂cfLebesgue, x ∈ cfFailure) :
    Tendsto (fun n ↦ cfLebesgue.real {x | 2 * n + 2 < antidiag (cfQuot x) n})
      atTop (𝓝 0) := by
  let D : ℕ → ℝ → ℕ := fun n x ↦ ∑ i ∈ range (n + 1), diag (cfQuot x) i
  have hm : ∀ n, Measurable (D n) := by
    intro n
    have he : D n = fun x ↦ cfDiagSum n (cfPrefix n x) := by
      funext x; exact sum_diag_eq_cfDiagSum x n
    rw [he]
    exact Measurable.comp (g := fun w : Set.Iic n → ℕ ↦ cfDiagSum n w)
      (measurable_of_countable _) (measurable_cfPrefix n)
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := cfLebesgue) (A := ∅) MeasurableSet.empty
    (fun n ↦ measurableSet_lt measurable_const (hm n)) (by
      filter_upwards [hF] with x hx
      obtain ⟨C, hC⟩ := exists_sum_diag_le_of_eventually_le_one (cfQuot x) hx
      filter_upwards [eventually_ge_atTop C] with n hn
      simp only [Set.mem_empty_iff_false, iff_false, not_lt]
      have := hC n
      change D n x ≤ 2 * n + 2
      dsimp [D]
      omega)
  have ht' : Tendsto (fun n ↦ cfLebesgue.real {x | 2 * n + 2 < D n x}) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ cfLebesgue {x | 2 * n + 2 < D n x}) atTop (𝓝 0) := by
      simpa using ht
    simp_rw [measureReal_def]
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp h0
  have h2 : Tendsto (fun n ↦ 2 * cfLebesgue.real {x | 2 * n + 2 < D n x}) atTop (𝓝 0) := by
    simpa using ht'.const_mul 2
  exact squeeze_zero (fun n ↦ measureReal_nonneg)
    (fun n ↦ cf_measureReal_antidiag_gt_le n (2 * n + 2)) h2

/-- Under almost-sure failure, the reciprocal antidiagonal series diverges a.e. -/
theorem cf_ae_not_summable_antidiag_of_ae_failure (hF : ∀ᵐ x ∂cfLebesgue, x ∈ cfFailure) :
    ∀ᵐ x ∂cfLebesgue, ¬Summable (fun n ↦ (1 : ℝ) / (antidiag (cfQuot x) n + 2)) := by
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
  refine cf_ae_not_summable_of_vanishing_lowerTail cfLebesgue
    (fun n x ↦ (1 : ℝ) / (antidiag (cfQuot x) n + 2)) ?_ ?_
    w (fun n ↦ by dsimp [w]; positivity) hw ?_
  · intro n
    have he : (fun x ↦ (1 : ℝ) / (antidiag (cfQuot x) n + 2)) =
        fun x ↦ (fun w ↦ (1 : ℝ) / (cfDiagSum n (cfRevWord n w) + 2)) (cfPrefix n x) := by
      funext x; rw [antidiag_eq_cfDiagSum_rev]
    rw [he]
    exact Measurable.comp
      (g := fun w : Set.Iic n → ℕ ↦ (1 : ℝ) / (cfDiagSum n (cfRevWord n w) + 2))
      (measurable_of_countable _) (measurable_cfPrefix n)
  · intro n x
    positivity
  · have he (n : ℕ) : {x | (1 : ℝ) / (antidiag (cfQuot x) n + 2) < w n} =
        {x | 2 * n + 2 < antidiag (cfQuot x) n} := by
      ext x
      dsimp [w]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast
      simp only [one_mul]
      constructor <;> intro h <;> norm_cast at * <;> omega
    simp_rw [he]
    exact cf_tendsto_antidiag_large_zero hF

/-- **T2 by reflection.**  For Lebesgue-a.e. `x ∈ (0,1)`, the CF Gilbreath diagonal leaves
`{0,1}` infinitely often. -/
theorem cf_diag_escapes_by_reflection :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) := by
  rcases cf_failure_zero_or_one with hz | ho
  · have hnot : ∀ᵐ x ∂cfLebesgue, x ∉ cfFailure := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    filter_upwards [hnot] with x hx
    rw [Filter.Frequently]
    intro hev
    apply hx
    show ∀ᶠ n in atTop, diag (cfQuot x) n ≤ 1
    filter_upwards [hev] with n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hn
    omega
  · apply cf_diag_escapes_of_reciprocal_via_unsafeMass
    filter_upwards [cf_ae_not_summable_antidiag_of_ae_failure ho] with x hx _
    exact hx

end
end LeanFormalizations.Gilbreath
