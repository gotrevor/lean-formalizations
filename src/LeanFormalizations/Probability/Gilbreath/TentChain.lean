/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CFLevyCriterion

/-!
# The next diagonal entry as a tent-map chain of the next input

With the antidiagonal `v_j = row a j (n - j)` (`j ≤ n`) fixed, the next antidiagonal is
`u_0 = a (n+1)`, `u_{j+1} = |u_j - v_j|`; so `diag a (n+1) = tentChain v (n+1) (a (n+1))`.
As a function of the fresh input `t`, the chain moves by exactly `±1` per unit step of `t`,
has parity `t + S`, and equals `t - S` once `t ≥ S = antidiag a n`.

Consequences for T2: the unsafe set `cfUnsafe x m` is the super-level set `{G ≥ 2}` of
such a lattice walk `G`, it contains every `t ≥ S + 2`, and `cfUnsafeMass x m ≥ 1/(S+2)`
(`cfUnsafeMass_ge_inv_antidiag`).  In particular the reciprocal route is a special case of
the exact criterion `cf_T2_iff_unsafeMass`.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter Topology Finset

noncomputable section

/-- Iterated tent maps `t ↦ |t - v j|`, `j = 0, …, k-1`. -/
def tentChain (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | k + 1, t => Nat.dist (tentChain v k t) (v k)

theorem row_antidiag_succ_eq_tentChain (a : ℕ → ℕ) (n : ℕ) : ∀ k, k ≤ n + 1 →
    row a k (n + 1 - k) = tentChain (fun j ↦ row a j (n - j)) k (a (n + 1))
  | 0, _ => by simp [tentChain]
  | k + 1, hk => by
      rw [tentChain, ← row_antidiag_succ_eq_tentChain a n k (by omega),
        show n + 1 - (k + 1) = n - k by omega, row_succ,
        show n - k + 1 = n + 1 - k by omega, Nat.dist_comm]

/-- **The next diagonal entry is a tent chain of the next input.** -/
theorem diag_succ_eq_tentChain (a : ℕ → ℕ) (n : ℕ) :
    diag a (n + 1) = tentChain (fun j ↦ row a j (n - j)) (n + 1) (a (n + 1)) := by
  have h := row_antidiag_succ_eq_tentChain a n (n + 1) le_rfl
  rwa [Nat.sub_self] at h

/-- The antidiagonal sum is the sum of the tent parameters. -/
theorem antidiag_eq_sum (a : ℕ → ℕ) (n : ℕ) :
    antidiag a n = ∑ j ∈ range (n + 1), row a j (n - j) := rfl

/-- The chain only reads the first `k` tent parameters. -/
theorem tentChain_congr (v v' : ℕ → ℕ) (k t : ℕ) (h : ∀ j, j < k → v j = v' j) :
    tentChain v k t = tentChain v' k t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tentChain, tentChain, ih fun j hj ↦ h j (by omega), h k (by omega)]

/-- Unit steps of the input move the chain by exactly one. -/
theorem tentChain_succ_input (v : ℕ → ℕ) (k t : ℕ) :
    tentChain v k (t + 1) = tentChain v k t + 1 ∨
      tentChain v k (t + 1) + 1 = tentChain v k t := by
  induction k with
  | zero => simp [tentChain]
  | succ k ih =>
      simp only [tentChain, Nat.dist]
      rcases ih with h | h <;> omega

/-- Parity of the chain. -/
theorem tentChain_mod_two (v : ℕ → ℕ) (k t : ℕ) :
    tentChain v k t % 2 = (t + ∑ j ∈ range k, v j) % 2 := by
  induction k with
  | zero => simp [tentChain]
  | succ k ih =>
      rw [tentChain, sum_range_succ, Nat.dist]
      omega

/-- Above the total, the chain is a translation. -/
theorem tentChain_of_sum_le (v : ℕ → ℕ) (k t : ℕ) (h : ∑ j ∈ range k, v j ≤ t) :
    tentChain v k t = t - ∑ j ∈ range k, v j := by
  induction k with
  | zero => simp [tentChain]
  | succ k ih =>
      rw [sum_range_succ] at h
      rw [tentChain, ih (by omega), sum_range_succ, Nat.dist]
      omega

/-- The chain is `1`-Lipschitz in the input. -/
theorem tentChain_dist_le (v : ℕ → ℕ) (k t t' : ℕ) :
    Nat.dist (tentChain v k t) (tentChain v k t') ≤ Nat.dist t t' := by
  induction k with
  | zero => simp [tentChain]
  | succ k ih =>
      simp only [tentChain, Nat.dist] at *
      omega

/-! ## CF unsafe sets -/

/-- The CF unsafe set is the `≥ 2` super-level set of the tent chain of the observed
antidiagonal. -/
theorem cfUnsafe_eq_tentChain (x : ℝ) (m : ℕ) :
    cfUnsafe x m =
      {t | 2 ≤ tentChain (fun j ↦ row (cfQuot x) j (m - j)) (m + 1) t} := by
  ext t
  simp only [cfUnsafe, Set.mem_ofPred_eq]
  rw [diag_succ_eq_tentChain]
  have ht : cfAlt x m t (m + 1) = t := by simp [cfAlt]
  rw [ht]
  rw [tentChain_congr _ _ (m + 1) t fun j hj ↦ ?_]
  apply row_congr
  intro l _ hl
  simp only [cfAlt]
  rw [ite_eq_right (by omega)]

/-- Every digit beyond the spike threshold is unsafe. -/
theorem Ici_subset_cfUnsafe (x : ℝ) (m : ℕ) :
    Set.Ici (antidiag (cfQuot x) m + 2) ⊆ cfUnsafe x m := by
  intro t ht
  rw [cfUnsafe_eq_tentChain]
  simp only [Set.mem_Ici] at ht
  simp only [Set.mem_ofPred_eq]
  rw [antidiag_eq_sum] at ht
  rw [tentChain_of_sum_le _ _ _ (by omega)]
  omega

/-- The first-digit mass of `[K, ∞)` is at least `1/K`. -/
theorem tsum_cfGauss1_Ici_ge (K : ℕ) (hK : 1 ≤ K) (U : Set ℕ) (hU : Set.Ici K ⊆ U) :
    1 / (K : ℝ) ≤ ∑' t : U, cfGauss1 t := by
  rw [tsum_subtype U cfGauss1]
  have hs : Summable (U.indicator cfGauss1) :=
    summable_cfGauss1.indicator U
  have hfin : ∀ N, K ≤ N → 1 / (K : ℝ) - 1 / N ≤ ∑' t, U.indicator cfGauss1 t := by
    intro N hN
    have h2 := sum_cfDigitMinorant_Ico K hK N hN
    simp only [cfDigitMinorant_eq] at h2
    rw [← sum_div] at h2
    have hsum : ∑ t ∈ Ico K N, cfGauss1 t = 1 / K - 1 / N := by
      field_simp at h2 ⊢
      linarith
    rw [← hsum]
    calc ∑ t ∈ Ico K N, cfGauss1 t = ∑ t ∈ Ico K N, U.indicator cfGauss1 t :=
          sum_congr rfl fun t ht ↦ by
            rw [Set.indicator_of_mem (hU (Set.mem_Ici.2 (mem_Ico.1 ht).1))]
      _ ≤ ∑' t, U.indicator cfGauss1 t :=
          hs.sum_le_tsum _ fun t _ ↦ Set.indicator_nonneg (fun t _ ↦ cfGauss1_nonneg t) t
  have hlim : Tendsto (fun N : ℕ ↦ 1 / (K : ℝ) - 1 / N) atTop (𝓝 (1 / K - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim ((eventually_ge_atTop K).mono hfin)

/-- **Spike part of the unsafe mass.** -/
theorem cfUnsafeMass_ge_inv_antidiag (x : ℝ) (m : ℕ) :
    1 / ((antidiag (cfQuot x) m : ℝ) + 2) ≤ cfUnsafeMass x m := by
  have h := tsum_cfGauss1_Ici_ge (antidiag (cfQuot x) m + 2) (by omega) _
    (Ici_subset_cfUnsafe x m)
  push_cast at h
  exact h

/-- The reciprocal route recovered from the exact criterion (control: the new criterion
subsumes the old sufficient condition). -/
theorem cf_diag_escapes_of_reciprocal_via_unsafeMass
    (hrecip : ∀ᵐ x ∂cfLebesgue,
      (¬∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) →
        ¬Summable (fun n ↦ (1 : ℝ) / (antidiag (cfQuot x) n + 2))) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) := by
  apply cf_diag_escapes_of_unsafeMass
  filter_upwards [hrecip] with x hx hno hs
  exact hx hno (Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (cfUnsafeMass_ge_inv_antidiag x) hs)

end
end LeanFormalizations.Gilbreath
