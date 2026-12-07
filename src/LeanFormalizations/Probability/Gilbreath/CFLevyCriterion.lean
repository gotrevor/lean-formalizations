/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CFCylinderLaw
import LeanFormalizations.Probability.Gilbreath.AtomTrials

/-!
# An exact Lévy criterion for T2

Given the observed digits `a₀,…,a_m` of `x`, the next diagonal entry `diag (m+1)` is a function
of the next digit `t` alone; call `t` *unsafe* if that entry is `≥ 2`.  Let
`cfUnsafeMass x m = ∑_{t unsafe} 1/(t(t+1))`, the Lebesgue first-digit mass of the unsafe
next digits.

The CF conditional law of the next digit is pinned two-sided against `1/(t(t+1))`
(lower: `cfClassical_atom`; upper: `cf_atom_upper`, from exact cylinder lengths).  With the
Lévy conditional Borel–Cantelli lemma this gives, for Lebesgue-a.e. `x`,

  `diag (cfQuot x)` escapes `{0,1}` infinitely often  ↔  `¬ Summable (cfUnsafeMass x)`.

So **T2 is equivalent to** `∀ᵐ x, ¬ Summable (cfUnsafeMass x)` (`cf_T2_iff_unsafeMass`): the
crux is a purely pathwise divergence statement, with no loss.  The reciprocal premise of
`cf_diag_escapes_of_wordSafe_reciprocal` is the special case keeping only the spike digits
`t ≥ S + 2`.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section

/-! ## Conditional expectation on a countable observed variable -/

/-- Almost every point lies in a fiber of positive mass, for a countable observed variable. -/
theorem ae_fiber_measureReal_ne_zero
    {Ω D : Type*} [mΩ : MeasurableSpace Ω] [Countable D]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → D) :
    ∀ᵐ ω ∂μ, μ.real (f ⁻¹' {f ω}) ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hsub : {ω | μ.real (f ⁻¹' {f ω}) = 0} ⊆
      ⋃ b ∈ {b : D | μ.real (f ⁻¹' {b}) = 0}, f ⁻¹' {b} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    exact ⟨f ω, hω, rfl⟩
  apply measure_mono_null hsub
  refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun b hb ↦ ?_
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hb

/-- Conditioning on a countable observed variable is division by fiber mass, a.e. -/
theorem condExp_indicator_eq_fiber_ratio
    {Ω D : Type*} [mΩ : MeasurableSpace Ω] [mD : MeasurableSpace D]
    [Countable D] [MeasurableSingletonClass D]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → D) (hf : Measurable f)
    (B : Set Ω) (hB : MeasurableSet B) :
    ∀ᵐ ω ∂μ, μ[B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap f mD] ω =
      μ.real (f ⁻¹' {f ω} ∩ B) / μ.real (f ⁻¹' {f ω}) := by
  set m := MeasurableSpace.comap f mD
  have hm : m ≤ mΩ := hf.comap_le
  set h := μ[B.indicator (fun _ ↦ (1 : ℝ)) | m]
  have hsm : StronglyMeasurable[m] h := stronglyMeasurable_condExp
  have hconst : ∀ ω ω', f ω' = f ω → h ω' = h ω := by
    intro ω ω' he
    have hmeas : MeasurableSet[m] {x | h x = h ω} :=
      hsm.measurable (measurableSet_singleton (h ω))
    obtain ⟨T, -, hT⟩ := MeasurableSpace.measurableSet_comap.mp hmeas
    have hω : ω ∈ f ⁻¹' T := by rw [hT]; rfl
    have hω' : ω' ∈ f ⁻¹' T := by
      simp only [Set.mem_preimage] at hω ⊢
      rwa [he]
    rw [hT] at hω'
    exact hω'
  have hfib : ∀ b, MeasurableSet[m] (f ⁻¹' {b}) := fun b ↦ ⟨{b}, measurableSet_singleton b, rfl⟩
  have hint : ∀ ω, h ω * μ.real (f ⁻¹' {f ω}) = μ.real (f ⁻¹' {f ω} ∩ B) := by
    intro ω
    have h1 := setIntegral_condExp hm ((integrable_const (1 : ℝ) (μ := μ)).indicator hB) (hfib (f ω))
    rw [setIntegral_indicator hB, setIntegral_congr_fun (hm _ (hfib (f ω)))
      (fun x hx ↦ hconst ω x hx), setIntegral_const, setIntegral_const] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rw [mul_comm, h1]
  have hnull := @ae_fiber_measureReal_ne_zero Ω D mΩ _ μ _ f
  filter_upwards [hnull] with ω hω
  exact eq_div_of_mul_eq hω (hint ω)

/-! ## Two-sided one-digit bounds -/

/-- The Lebesgue first-digit law `P(a₁ = t) = 1/(t(t+1))`; the value at `0` is `0`. -/
def cfGauss1 (t : ℕ) : ℝ := 1 / ((t : ℝ) * (t + 1))

theorem cfGauss1_nonneg (t : ℕ) : 0 ≤ cfGauss1 t := by unfold cfGauss1; positivity

theorem cfDigitMinorant_eq (t : ℕ) : cfDigitMinorant t = cfGauss1 t / 2 := by
  unfold cfDigitMinorant cfGauss1
  rw [div_div]
  congr 1
  ring

theorem summable_cfGauss1 : Summable cfGauss1 := by
  refine Summable.of_nonneg_of_le cfGauss1_nonneg (fun t ↦ ?_)
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [cfGauss1]
  · unfold cfGauss1
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith

theorem cf_atom_upper_ineq (q q' r : ℝ) (hq : 1 ≤ q) (hq' : 0 ≤ q') (hqq : q' ≤ q) (hr : 1 ≤ r) :
    1 / ((r * q + q') * ((r * q + q') + q)) ≤
      2 * (1 / (r * (r + 1))) * (1 / (q * (q + q'))) := by
  have hrw : 2 * (1 / (r * (r + 1))) * (1 / (q * (q + q'))) =
      2 / (r * (r + 1) * (q * (q + q'))) := by field_simp
  rw [hrw, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith [mul_nonneg hq' (by positivity : (0 : ℝ) ≤ r * (r + 1)),
    mul_nonneg (mul_nonneg hq' hq') (by positivity : (0 : ℝ) ≤ r),
    mul_nonneg (sub_nonneg.2 hqq) (by positivity : (0 : ℝ) ≤ r * (r + 1) * q),
    mul_nonneg hq' (by positivity : (0 : ℝ) ≤ r * q), mul_nonneg hq' hq']

/-- **Upper one-digit bound**: `P(a_{n+1} = t | prefix) ≤ 2/(t(t+1))`. -/
theorem cf_atom_upper (n t : ℕ) (w : Set.Iic n → ℕ) :
    cfLebesgue.real (cfCylinder n w ∩ {x | cfQuot x (n + 1) = t}) ≤
      2 * cfGauss1 t * cfLebesgue.real (cfCylinder n w) := by
  rw [cfLebesgue_real_eq, cfLebesgue_real_eq, cfCylinder_inter_Ioo,
    cfCylinder_digit_inter_Ioo]
  by_cases hpos : ∀ a ∈ cfWord n w ++ [t], 1 ≤ a
  · have hL : ∀ a ∈ cfWord n w, 1 ≤ a := fun a ha ↦ hpos a (List.mem_append_left _ ha)
    have ht : 1 ≤ t := hpos t (by simp)
    have hne := cfWord_ne_nil n w
    rw [measureReal_def, measureReal_def, NormalNumbers.volume_cfCylinder _ hne hL,
      NormalNumbers.volume_cfCylinder _ (by simp) hpos, NormalNumbers.cfK_concat _ t hne,
      List.dropLast_concat, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have hq := NormalNumbers.one_le_cfK _ hL
    have hqq := NormalNumbers.cfK_dropLast_le _ hL
    unfold cfGauss1
    push_cast
    exact cf_atom_upper_ineq _ _ _ (by exact_mod_cast hq) (by positivity)
      (by exact_mod_cast hqq) (by exact_mod_cast ht)
  · rw [measureReal_def, volume_cfCylinder_of_zero_digit _ hpos]
    simp only [ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (cfGauss1_nonneg t)) measureReal_nonneg

/-- The next digit falls in `U` with probability between `γ(U)/2` and `2γ(U)` given any
prefix, where `γ(U) = ∑_{t∈U} 1/(t(t+1))`. -/
theorem cf_digitSet_bounds (n : ℕ) (w : Set.Iic n → ℕ) (U : Set ℕ) :
    (∑' t : U, cfGauss1 t) / 2 * cfLebesgue.real (cfCylinder n w) ≤
        cfLebesgue.real (cfCylinder n w ∩ {x | cfQuot x (n + 1) ∈ U}) ∧
      cfLebesgue.real (cfCylinder n w ∩ {x | cfQuot x (n + 1) ∈ U}) ≤
        2 * (∑' t : U, cfGauss1 t) * cfLebesgue.real (cfCylinder n w) := by
  set C := cfCylinder n w
  have hC : MeasurableSet C := measurableSet_cfCylinder n w
  have hsum := hasSum_measureReal_fibers (cfLebesgue.restrict C) (fun x ↦ cfQuot x (n + 1))
    (measurable_cfQuot _) U
  simp only [measureReal_restrict_apply' hC] at hsum
  have hset : ∀ V : Set ℕ, (fun x ↦ cfQuot x (n + 1)) ⁻¹' V ∩ C =
      C ∩ {x | cfQuot x (n + 1) ∈ V} := fun V ↦ Set.inter_comm _ _
  have hγ : HasSum (fun t : U ↦ cfGauss1 t) (∑' t : U, cfGauss1 t) :=
    (summable_cfGauss1.comp_injective Subtype.val_injective).hasSum
  rw [hset] at hsum
  constructor
  · refine hasSum_le (fun b ↦ ?_) ((hγ.div_const 2).mul_right _) hsum
    rw [hset]
    simp only [Set.mem_singleton_iff]
    rw [← cfDigitMinorant_eq]
    exact cfClassical_atom n b w
  · refine hasSum_le (fun b ↦ ?_) hsum ((hγ.mul_left 2).mul_right _)
    rw [hset]
    simp only [Set.mem_singleton_iff]
    exact cf_atom_upper n b w

/-! ## The unsafe next digits and the Lévy equivalence -/

/-- The input that agrees with `cfQuot x` except that digit `m+1` is replaced by `t`. -/
def cfAlt (x : ℝ) (m t : ℕ) : ℕ → ℕ := fun j ↦ if j = m + 1 then t else cfQuot x j

/-- Next digits that would make the diagonal entry at `m+1` escape `{0,1}`, given the
observed digits `0..m` of `x`. -/
def cfUnsafe (x : ℝ) (m : ℕ) : Set ℕ := {t | 2 ≤ diag (cfAlt x m t) (m + 1)}

/-- First-digit (`1/(t(t+1))`) mass of the unsafe next digits. -/
def cfUnsafeMass (x : ℝ) (m : ℕ) : ℝ := ∑' t : cfUnsafe x m, cfGauss1 t

theorem cfUnsafeMass_nonneg (x : ℝ) (m : ℕ) : 0 ≤ cfUnsafeMass x m :=
  tsum_nonneg fun t ↦ cfGauss1_nonneg t

/-- On the prefix cylinder of `x`, escaping at `m+1` means drawing an unsafe digit. -/
theorem escape_iff_mem_cfUnsafe (x y : ℝ) (m : ℕ) (h : cfPrefix m y = cfPrefix m x) :
    2 ≤ diag (cfQuot y) (m + 1) ↔ cfQuot y (m + 1) ∈ cfUnsafe x m := by
  have he : diag (cfQuot y) (m + 1) = diag (cfAlt x m (cfQuot y (m + 1))) (m + 1) := by
    unfold diag
    apply row_congr
    intro l _ hl
    unfold cfAlt
    split_ifs with hlm
    · rw [hlm]
    · have := congrFun h ⟨l, Set.mem_Iic.2 (by omega)⟩
      exact this
  rw [he]
  rfl

/-- The escape events are adapted to the CF filtration. -/
theorem measurableSet_cfEscape (n : ℕ) :
    MeasurableSet[cfFiltration n] {x | 2 ≤ diag (cfQuot x) n} := by
  have hm := stronglyMeasurable_prefixFunctional_natural (fun n x ↦ cfQuot x n)
    measurable_cfQuot n (fun a ↦ diag a n) (fun a b hab ↦ by
      unfold diag
      exact row_congr a b n 0 fun l _ hl ↦ hab l (by omega))
  exact stronglyMeasurable_const.measurableSet_le hm

/-- **Exact Lévy criterion for the CF diagonal.**  For Lebesgue-a.e. `x ∈ (0,1)`, the diagonal
escapes `{0,1}` infinitely often iff the unsafe first-digit masses are not summable. -/
theorem cf_escape_iff_not_summable_unsafeMass :
    ∀ᵐ x ∂cfLebesgue, (∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) ↔
      ¬Summable (cfUnsafeMass x) := by
  set s : ℕ → Set ℝ := fun n ↦ {x | 2 ≤ diag (cfQuot x) n}
  have hlevy := ae_mem_limsup_atTop_iff cfLebesgue (ℱ := cfFiltration) measurableSet_cfEscape
  set r : ℝ → ℕ → ℝ := fun x k ↦
    cfLebesgue.real (cfCylinder k (cfPrefix k x) ∩ s (k + 1)) /
      cfLebesgue.real (cfCylinder k (cfPrefix k x))
  have hce : ∀ᵐ x ∂cfLebesgue, ∀ k,
      cfLebesgue[(s (k + 1)).indicator (1 : ℝ → ℝ) | cfFiltration k] x = r x k := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h := condExp_indicator_eq_fiber_ratio cfLebesgue (cfPrefix k) (measurable_cfPrefix k)
      (s (k + 1)) (cfFiltration.le (k + 1) _ (measurableSet_cfEscape (k + 1)))
    rw [← cfFiltration_eq_comap_prefix] at h
    exact h
  have hpos : ∀ᵐ x ∂cfLebesgue, ∀ k,
      cfLebesgue.real (cfCylinder k (cfPrefix k x)) ≠ 0 :=
    ae_all_iff.2 fun k ↦ ae_fiber_measureReal_ne_zero cfLebesgue (cfPrefix k)
  filter_upwards [hlevy, hce, hpos] with x hl hc hp
  have hbounds : ∀ k, cfUnsafeMass x k / 2 ≤ r x k ∧ r x k ≤ 2 * cfUnsafeMass x k := by
    intro k
    have hset : cfCylinder k (cfPrefix k x) ∩ s (k + 1) =
        cfCylinder k (cfPrefix k x) ∩ {y | cfQuot y (k + 1) ∈ cfUnsafe x k} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, s]
      constructor
      · rintro ⟨hy, he⟩
        exact ⟨hy, (escape_iff_mem_cfUnsafe x y k hy).1 he⟩
      · rintro ⟨hy, he⟩
        exact ⟨hy, (escape_iff_mem_cfUnsafe x y k hy).2 he⟩
    obtain ⟨hlo, hhi⟩ := cf_digitSet_bounds k (cfPrefix k x) (cfUnsafe x k)
    have hC : 0 < cfLebesgue.real (cfCylinder k (cfPrefix k x)) :=
      lt_of_le_of_ne measureReal_nonneg (hp k).symm
    simp only [r]
    rw [hset]
    constructor
    · rw [le_div_iff₀ hC]; exact hlo
    · rw [div_le_iff₀ hC]; exact hhi
  have hr0 : ∀ k, 0 ≤ r x k := fun k ↦ div_nonneg measureReal_nonneg measureReal_nonneg
  have hsum : Summable (r x) ↔ Summable (cfUnsafeMass x) := by
    constructor
    · intro h
      exact Summable.of_nonneg_of_le (cfUnsafeMass_nonneg x) (fun k ↦ by
        have := (hbounds k).1; linarith) (h.mul_left 2)
    · intro h
      exact Summable.of_nonneg_of_le hr0 (fun k ↦ (hbounds k).2) (h.mul_left 2)
  have hfreq : (∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) ↔ x ∈ limsup s atTop := by
    rw [mem_limsup_iff_frequently_mem]
    apply frequently_congr
    filter_upwards with i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s, Set.mem_ofPred_eq]
    omega
  rw [hfreq, hl, ← hsum, not_summable_iff_tendsto_nat_atTop_of_nonneg hr0]
  apply iff_of_eq
  congr 1
  funext n
  exact Finset.sum_congr rfl fun k _ ↦ hc k

/-- **T2 is equivalent to divergence of the unsafe masses**, a pathwise statement. -/
theorem cf_T2_iff_unsafeMass :
    (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) ↔
      ∀ᵐ x ∂cfLebesgue, ¬Summable (cfUnsafeMass x) := by
  constructor
  · intro h
    filter_upwards [h, cf_escape_iff_not_summable_unsafeMass] with x hx he
    exact he.1 hx
  · intro h
    filter_upwards [h, cf_escape_iff_not_summable_unsafeMass] with x hx he
    exact he.2 hx

/-- Failure-localized sufficient form: T2 follows if a.e. failure path has non-summable
unsafe masses. -/
theorem cf_diag_escapes_of_unsafeMass
    (h : ∀ᵐ x ∂cfLebesgue,
      (¬∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) → ¬Summable (cfUnsafeMass x)) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) := by
  filter_upwards [h, cf_escape_iff_not_summable_unsafeMass] with x hx he
  by_contra hno
  exact hno (he.2 (hx hno))

end
end LeanFormalizations.Gilbreath
