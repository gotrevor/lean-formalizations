/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.UniformCrux
import Mathlib.Analysis.PSeries

/-!
# Reflection for continued fractions

T1 is proved by *finite-prefix reflection*: reversing the input prefix
`a 0, …, a n` exchanges the two boundaries of the Gilbreath triangle, so the antidiagonal
mass `S n` has the law of the cumulative diagonal sum `∑_{i ≤ n} d i`.

CF digits are not exchangeable, but reversal distorts cylinder masses by at most a factor
`2`.  The continuant is reversal-symmetric (`cfK_reverse`), and
`|I_w| = 1/(q(q+q'))` with `q' ≤ q` lies in `[1/(2q²), 1/q²]`.  Hence
`|I_w| ≤ 2 |I_{rev w}|` (`cf_volume_cylinder_le_two_reverse`), and every prefix event and
its reflection have comparable Lebesgue mass (`cf_reverse_prefix_measureReal_le`).

Consequence (`cf_measureReal_antidiag_gt_le`):
`λ(S n > K) ≤ 2 λ(∑_{i ≤ n} d i > K)` for the digits `cfQuot`.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter Topology Finset

noncomputable section

/-! ## Continuant reversal -/

/-- Continuants are invariant under reversing the word. -/
theorem cfK_reverse : ∀ (L : List ℕ), NormalNumbers.cfK L.reverse = NormalNumbers.cfK L
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
      have h1 := cfK_reverse (b :: l)
      have h2 := cfK_reverse l
      rw [List.reverse_cons, NormalNumbers.cfK_concat _ a (by simp), h1]
      have hd : (b :: l).reverse.dropLast = l.reverse := by
        rw [List.reverse_cons, List.dropLast_concat]
      rw [hd, h2]
      simp [NormalNumbers.cfK]
termination_by L => L.length

/-! ## Gilbreath reflection (deterministic) -/

/-- Reverse the indices through `n`, fixing all later indices. -/
def cfRevIdx (n k : ℕ) : ℕ := if k ≤ n then n - k else k

/-- Reflection reverses each row of the finite triangle. -/
theorem row_cfRevIdx (a : ℕ → ℕ) (n i j : ℕ) (h : i + j ≤ n) :
    row (fun k ↦ a (cfRevIdx n k)) i j = row a i (n - (i + j)) := by
  induction i generalizing j with
  | zero => simp [cfRevIdx, show j ≤ n by omega]
  | succ i ih =>
      rw [row_succ, ih j (by omega), ih (j + 1) (by omega), row_succ]
      have h₁ : n - (i + j) = n - (i + 1 + j) + 1 := by omega
      have h₂ : n - (i + (j + 1)) = n - (i + 1 + j) := by omega
      rw [h₁, h₂, Nat.dist_comm]

/-- The cumulative diagonal of the reflected prefix is the original antidiagonal sum. -/
theorem sum_diag_cfRevIdx (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (n + 1), diag (fun k ↦ a (cfRevIdx n k)) i) = antidiag a n := by
  apply sum_congr rfl
  intro i hi
  simpa [diag] using row_cfRevIdx a n i 0 (by simpa using mem_range.1 hi)

/-- The cumulative diagonal through `n` only reads the inputs through `n`. -/
theorem sum_diag_congr (a b : ℕ → ℕ) (n : ℕ) (h : ∀ l, l ≤ n → a l = b l) :
    (∑ i ∈ range (n + 1), diag a i) = ∑ i ∈ range (n + 1), diag b i := by
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.1 hi
  exact row_congr a b i 0 (fun l _ hl ↦ h l (by omega))

/-! ## Words -/

/-- Extend a prefix word by zeros. -/
def cfExt (n : ℕ) (w : Set.Iic n → ℕ) : ℕ → ℕ :=
  fun k ↦ if h : k ≤ n then w ⟨k, Set.mem_Iic.2 h⟩ else 0

/-- Reverse a prefix word. -/
def cfRevWord (n : ℕ) (w : Set.Iic n → ℕ) : Set.Iic n → ℕ :=
  fun j ↦ w ⟨n - j, Set.mem_Iic.2 (Nat.sub_le _ _)⟩

theorem cfRevWord_involutive (n : ℕ) : Function.Involutive (cfRevWord n) := by
  intro w
  funext j
  have hj : (j : ℕ) ≤ n := j.2
  simp only [cfRevWord]
  congr 1
  ext
  simp only
  omega

/-- Cumulative diagonal sum of a word. -/
def cfDiagSum (n : ℕ) (w : Set.Iic n → ℕ) : ℕ :=
  ∑ i ∈ range (n + 1), diag (cfExt n w) i

theorem sum_diag_eq_cfDiagSum (x : ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), diag (cfQuot x) i) = cfDiagSum n (cfPrefix n x) := by
  apply sum_diag_congr
  intro l hl
  simp [cfExt, hl, cfPrefix]

theorem antidiag_eq_cfDiagSum_rev (x : ℝ) (n : ℕ) :
    antidiag (cfQuot x) n = cfDiagSum n (cfRevWord n (cfPrefix n x)) := by
  rw [← sum_diag_cfRevIdx]
  apply sum_diag_congr
  intro l hl
  simp [cfExt, hl, cfRevIdx, cfRevWord, cfPrefix]

theorem cfWord_cfRevWord (n : ℕ) (w : Set.Iic n → ℕ) :
    cfWord n (cfRevWord n w) = (cfWord n w).reverse := by
  apply List.ext_getElem
  · simp [cfWord]
  · intro i h1 h2
    simp only [cfWord, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, cfRevWord]
    congr 2

/-! ## Cylinder reversal -/

/-- The two-sided length bounds `1/(2q²) ≤ |I_w| ≤ 1/q²` give reversal distortion `≤ 2`. -/
theorem cf_list_volume_le_two_reverse (L : List ℕ) :
    volume.real (NormalNumbers.cfCylinder L) ≤
      2 * volume.real (NormalNumbers.cfCylinder L.reverse) := by
  by_cases hpos : ∀ a ∈ L, 1 ≤ a
  · rcases eq_or_ne L [] with rfl | hL
    · simp only [List.reverse_nil]
      linarith [measureReal_nonneg (μ := volume) (s := NormalNumbers.cfCylinder ([] : List ℕ))]
    have hposr : ∀ a ∈ L.reverse, 1 ≤ a := fun a ha ↦ hpos a (List.mem_reverse.1 ha)
    have hLr : L.reverse ≠ [] := by simpa using hL
    rw [measureReal_def, measureReal_def, NormalNumbers.volume_cfCylinder L hL hpos,
      NormalNumbers.volume_cfCylinder _ hLr hposr, cfK_reverse,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hq : (1 : ℝ) ≤ NormalNumbers.cfK L := by exact_mod_cast NormalNumbers.one_le_cfK L hpos
    have hq1 : (NormalNumbers.cfK L.dropLast : ℝ) ≤ NormalNumbers.cfK L := by
      exact_mod_cast NormalNumbers.cfK_dropLast_le L hpos
    have hq2 : (NormalNumbers.cfK L.reverse.dropLast : ℝ) ≥ 0 := by positivity
    have hq3 : (NormalNumbers.cfK L.reverse.dropLast : ℝ) ≤ NormalNumbers.cfK L := by
      have := NormalNumbers.cfK_dropLast_le L.reverse hposr
      rw [cfK_reverse] at this
      exact_mod_cast this
    set q : ℝ := (NormalNumbers.cfK L : ℝ)
    set q1 : ℝ := (NormalNumbers.cfK L.dropLast : ℝ)
    set q2 : ℝ := (NormalNumbers.cfK L.reverse.dropLast : ℝ)
    rw [div_le_iff₀ (by positivity)]
    rw [show 2 * (1 / (q * (q + q2))) * (q * (q + q1)) = 2 * (q + q1) / (q + q2) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    have hq0 : (0 : ℝ) ≤ q1 := by positivity
    nlinarith
  · rw [measureReal_def, volume_cfCylinder_of_zero_digit L hpos]
    simp

/-- **Cylinder reversal.**  A prefix cylinder has at most twice the Lebesgue mass of its
reversal. -/
theorem cf_volume_cylinder_le_two_reverse (n : ℕ) (w : Set.Iic n → ℕ) :
    cfLebesgue.real (cfCylinder n w) ≤ 2 * cfLebesgue.real (cfCylinder n (cfRevWord n w)) := by
  rw [cfLebesgue_real_eq, cfLebesgue_real_eq, cfCylinder_inter_Ioo, cfCylinder_inter_Ioo,
    cfWord_cfRevWord]
  exact cf_list_volume_le_two_reverse _

/-- **Prefix reflection.**  For every set `S` of prefix words, the event that the reversed
prefix lies in `S` has at most twice the mass of the event that the prefix does. -/
theorem cf_reverse_prefix_measureReal_le (n : ℕ) (S : Set (Set.Iic n → ℕ)) :
    cfLebesgue.real (cfPrefix n ⁻¹' (cfRevWord n ⁻¹' S)) ≤
      2 * cfLebesgue.real (cfPrefix n ⁻¹' S) := by
  have hL := hasSum_measureReal_fibers cfLebesgue (cfPrefix n) (measurable_cfPrefix n)
    (cfRevWord n ⁻¹' S)
  have hR := (hasSum_measureReal_fibers cfLebesgue (cfPrefix n) (measurable_cfPrefix n)
    S).mul_left 2
  let e : (cfRevWord n ⁻¹' S) ≃ S :=
    { toFun := fun w ↦ ⟨cfRevWord n w.1, w.2⟩
      invFun := fun u ↦ ⟨cfRevWord n u.1, by
        show cfRevWord n (cfRevWord n u.1) ∈ S
        rw [cfRevWord_involutive n u.1]; exact u.2⟩
      left_inv := fun w ↦ Subtype.ext (cfRevWord_involutive n w.1)
      right_inv := fun u ↦ Subtype.ext (cfRevWord_involutive n u.1) }
  have hR' := (e.hasSum_iff (f := fun u : S ↦ 2 * cfLebesgue.real
    (cfPrefix n ⁻¹' {u.val}))).2 hR
  refine hasSum_le (fun w ↦ ?_) hL hR'
  exact cf_volume_cylinder_le_two_reverse n w.1

/-- **Reflection inequality for the antidiagonal.**
`λ(S n > K) ≤ 2 λ(∑_{i ≤ n} d i > K)`. -/
theorem cf_measureReal_antidiag_gt_le (n K : ℕ) :
    cfLebesgue.real {x | K < antidiag (cfQuot x) n} ≤
      2 * cfLebesgue.real {x | K < ∑ i ∈ range (n + 1), diag (cfQuot x) i} := by
  have h := cf_reverse_prefix_measureReal_le n {w | K < cfDiagSum n w}
  convert h using 3
  · ext x
    simp [antidiag_eq_cfDiagSum_rev]
  · ext x
    simp [sum_diag_eq_cfDiagSum]

/-! ## Marginal divergence (dependence-free) -/

/-- A marginal lower bound holding with probability tending to one forces almost-sure
divergence of a nonnegative series; dependence between terms is arbitrary.
(The dependent-process form of `ae_not_summable_of_vanishing_lowerTail`.) -/
theorem cf_ae_not_summable_of_vanishing_lowerTail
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
