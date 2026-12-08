/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CFReflection
import NormalNumbersCF.CFDensity
import LeanFormalizations.Probability.Gilbreath.ConditionalBlocks

/-!
# Zero-one law for CF Gilbreath failure

`cfFailure` is the set of `x` whose CF Gilbreath diagonal is eventually `≤ 1`.  We prove
`cfLebesgue cfFailure = 0` or `cfFailure` has full measure (`cf_failure_zero_or_one`).

Ingredients:

* **Bounded conditional density** (`normal-numbers`' `volume_inter_preimage_aux` and
  `tailDensity_mem_Icc`): for a genuine cylinder `I_w` and measurable `A ⊆ (0,1)`,
  `|I_w ∩ T^{-|w|} A| ∈ [λ(A)/2, 2 λ(A)] · |I_w|`.  The upper half makes every Gauss
  iterate nonsingular; the lower half is the Knopp-type minorization.
* **Column absorption** (deterministic): `diag a (n+1) = |diag (a ∘ succ) n - diag a n|`.
  If the shifted diagonal is eventually `≤ 1` and frequently nonzero, the original
  diagonal is eventually `≤ 1` (`eventually_diag_le_one_of_shift`).
* **Recurrence in every column**: `cf_ae_frequently_diag_ne_zero` pulled back by
  nonsingular iterates.  Hence a.e. `T^{-k} F ⊆ F`.
* **Lévy upward**: `P(F | ℱ_n) ≥ λ(F)/2` for all `n`, and `P(F | ℱ_n) → 1_F` a.e.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter Topology Finset

noncomputable section

/-! ## Deterministic column absorption -/

/-- One step down the left column: `diag a (n+1) = |diag (a ∘ succ) n - diag a n|`. -/
theorem row_shift (a : ℕ → ℕ) (i j : ℕ) :
    row (fun k ↦ a (k + 1)) i j = row a i (j + 1) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [row_succ, row_succ, ih, ih]

theorem diag_succ_eq_dist_shift (a : ℕ → ℕ) (n : ℕ) :
    diag a (n + 1) = Nat.dist (diag (fun k ↦ a (k + 1)) n) (diag a n) := by
  rw [diag, diag, diag, row_succ, row_shift, Nat.dist_comm]

/-- **Column absorption.**  If the shifted diagonal is eventually `≤ 1` and frequently
nonzero, the diagonal is eventually `≤ 1`. -/
theorem eventually_diag_le_one_of_shift (a : ℕ → ℕ)
    (h1 : ∀ᶠ n in atTop, diag (fun k ↦ a (k + 1)) n ≤ 1)
    (h2 : ∃ᶠ n in atTop, diag (fun k ↦ a (k + 1)) n ≠ 0) :
    ∀ᶠ n in atTop, diag a n ≤ 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  have hstep : ∀ n, diag a (n + 1) = Nat.dist (diag (fun k ↦ a (k + 1)) n) (diag a n) :=
    diag_succ_eq_dist_shift a
  -- once `≤ 1` after `N`, always `≤ 1`
  have habs : ∀ m, N ≤ m → diag a m ≤ 1 → ∀ j, diag a (m + j) ≤ 1 := by
    intro m hm h j
    induction j with
    | zero => simpa using h
    | succ j ih =>
        rw [← add_assoc, hstep]
        have := hN (m + j) (by omega)
        simp only [Nat.dist] at *
        omega
  by_contra hcon
  rw [not_eventually] at hcon
  -- all values after `N` are `≥ 2`
  have hbig : ∀ m, N ≤ m → 2 ≤ diag a m := by
    intro m hm
    by_contra hlt
    obtain ⟨m', hm', hbad⟩ := (frequently_atTop.1 hcon) m
    have := habs m hm (by omega) (m' - m)
    rw [Nat.add_sub_cancel' hm'] at this
    exact hbad this
  -- nonincreasing after `N`, with a unit drop whenever `c = 1`
  have hdec : ∀ k, ∃ m, N ≤ m ∧ diag a m + k ≤ diag a N := by
    intro k
    induction k with
    | zero => exact ⟨N, le_rfl, by simp⟩
    | succ k ih =>
        obtain ⟨m, hm, hk⟩ := ih
        obtain ⟨m', hm', hc⟩ := (frequently_atTop.1 h2) m
        have hmono : ∀ j, diag a (m + j) ≤ diag a m := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
              rw [← add_assoc, hstep]
              have := hN (m + j) (by omega)
              have := hbig (m + j) (by omega)
              simp only [Nat.dist] at *
              omega
        refine ⟨m' + 1, by omega, ?_⟩
        rw [hstep]
        have h1' := hN m' (by omega)
        have h2' := hbig m' (by omega)
        have h3' := hmono (m' - m)
        rw [Nat.add_sub_cancel' hm'] at h3'
        simp only [Nat.dist]
        omega
  obtain ⟨m, _, hm⟩ := hdec (diag a N + 1)
  omega

/-! ## Failure event -/

/-- Sequences whose Gilbreath diagonal is eventually `≤ 1`. -/
def gilbreathFailSeq : Set (ℕ → ℕ) := {a | ∀ᶠ n in atTop, diag a n ≤ 1}

/-- Reals whose CF Gilbreath diagonal is eventually `≤ 1`. -/
def cfFailure : Set ℝ := {x | cfQuot x ∈ gilbreathFailSeq}

theorem measurable_row_seq (i j : ℕ) : Measurable (fun a : ℕ → ℕ ↦ row a i j) := by
  induction i generalizing j with
  | zero => exact measurable_pi_apply j
  | succ i ih =>
      have h : Measurable (fun p : ℕ × ℕ ↦ Nat.dist p.1 p.2) := measurable_of_countable _
      exact h.comp ((ih j).prodMk (ih (j + 1)))

theorem measurableSet_gilbreathFailSeq : MeasurableSet gilbreathFailSeq := by
  have he : gilbreathFailSeq = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {a | diag a n ≤ 1} := by
    ext a
    simp [gilbreathFailSeq, eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_row_seq n 0) measurable_const

theorem measurable_cfQuot_seq : Measurable (fun x : ℝ ↦ cfQuot x) :=
  measurable_pi_iff.mpr measurable_cfQuot

theorem measurableSet_cfFailure : MeasurableSet cfFailure :=
  measurable_cfQuot_seq measurableSet_gilbreathFailSeq

/-! ## Gauss iterates -/

/-- Iterated shift identity on `[0,1)`. -/
theorem cfQuot_gaussMap_iterate (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (k n : ℕ) :
    cfQuot (gaussMap^[k] x) n = cfQuot x (n + k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih (gaussMap x) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        ← cfQuot_gaussMap x hx]
      ring_nf

/-- Lower bound of the conditional density on genuine list cylinders. -/
theorem nn_volume_inter_preimage_ge (L : List ℕ) (hpos : ∀ a ∈ L, 1 ≤ a) (A : Set ℝ)
    (hA : MeasurableSet A) (hA1 : A ⊆ Set.Ioo (0 : ℝ) 1) :
    volume.real A / 2 * volume.real (NormalNumbers.cfCylinder L) ≤
      volume.real (NormalNumbers.cfCylinder L ∩ (NormalNumbers.gaussMap^[L.length]) ⁻¹' A) := by
  have hAfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hA1)
  have ht := NormalNumbers.tParam_mem_Icc L hpos
  have hbd : ∀ y ∈ A, NormalNumbers.tailDensity (NormalNumbers.tParam L) y ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    fun y hy ↦ NormalNumbers.tailDensity_mem_Icc ht ⟨(hA1 hy).1.le, (hA1 hy).2.le⟩
  have hmeas : Measurable (NormalNumbers.tailDensity (NormalNumbers.tParam L)) := by
    unfold NormalNumbers.tailDensity; fun_prop
  have hint : IntegrableOn (NormalNumbers.tailDensity (NormalNumbers.tParam L)) A volume := by
    refine Measure.integrableOn_of_bounded (M := 2) hAfin hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hA]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have := hbd y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [this.1])]
    exact this.2
  have hge : 1 / 2 * volume.real A ≤
      ∫ y in A, NormalNumbers.tailDensity (NormalNumbers.tParam L) y :=
    setIntegral_ge_of_const_le_real hA hAfin (fun y hy ↦ (hbd y hy).1) hint
  rw [measureReal_def (s := NormalNumbers.cfCylinder L ∩ _),
    NormalNumbers.volume_inter_preimage_aux L hpos A hA hA1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [measureReal_nonneg (μ := volume) (s := A)])]
  rw [← measureReal_def]
  have h0 : 0 ≤ volume.real (NormalNumbers.cfCylinder L) := measureReal_nonneg
  nlinarith

/-- Null sets pull back to null sets on genuine list cylinders. -/
theorem nn_volume_inter_preimage_null (L : List ℕ) (hpos : ∀ a ∈ L, 1 ≤ a) (A : Set ℝ)
    (hA : MeasurableSet A) (hA1 : A ⊆ Set.Ioo (0 : ℝ) 1) (h0 : volume A = 0) :
    volume (NormalNumbers.cfCylinder L ∩ (NormalNumbers.gaussMap^[L.length]) ⁻¹' A) = 0 := by
  rw [NormalNumbers.volume_inter_preimage_aux L hpos A hA hA1, setIntegral_measure_zero _ h0]
  simp

/-- An irrational point of `(0,1)` lies in the genuine cylinder of its first `k` digits. -/
theorem mem_nn_cfCylinder_ofFn (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    x ∈ NormalNumbers.cfCylinder (List.ofFn fun i : Fin k ↦ NormalNumbers.cfDigit x i) := by
  refine ⟨hx, fun i hi ↦ ?_⟩
  simp only [List.length_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

/-- **Nonsingularity.**  Gauss iterates pull Lebesgue-null sets back to null sets. -/
theorem cf_ae_comp_gaussMap_iterate (k : ℕ) {p : ℝ → Prop} (hp : ∀ᵐ y ∂cfLebesgue, p y) :
    ∀ᵐ x ∂cfLebesgue, p (gaussMap^[k] x) := by
  set N := toMeasurable cfLebesgue {y | ¬p y}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : cfLebesgue N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hp
  have hN0' : volume (N ∩ Set.Ioo 0 1) = 0 := by
    rw [cfLebesgue, Measure.restrict_apply hNm] at hN0; exact hN0
  rw [ae_iff, cfLebesgue, Measure.restrict_apply' measurableSet_Ioo]
  let U : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ ⋃ (L : List ℕ) (_ : ∀ a ∈ L, 1 ≤ a)
      (_ : L.length = k), NormalNumbers.cfCylinder L ∩
        (NormalNumbers.gaussMap^[L.length]) ⁻¹' (N ∩ Set.Ioo 0 1)
  have hU : volume U = 0 := by
    refine measure_union_null ((Set.countable_range _).measure_zero _) ?_
    refine measure_iUnion_null fun L ↦ measure_iUnion_null fun hpos ↦
      measure_iUnion_null fun _ ↦ ?_
    exact nn_volume_inter_preimage_null L hpos _ (hNm.inter measurableSet_Ioo)
      Set.inter_subset_right hN0'
  refine measure_mono_null (fun x ⟨hx, hx01⟩ ↦ ?_) hU
  by_cases hirr : Irrational x
  · right
    simp only [Set.mem_iUnion]
    refine ⟨List.ofFn fun i : Fin k ↦ NormalNumbers.cfDigit x i, fun a ha ↦ ?_,
      by simp, mem_nn_cfCylinder_ofFn x hx01 k, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact NormalNumbers.one_le_cfDigit x hirr hx01 i
    · simp only [List.length_ofFn, Set.mem_preimage, nn_gaussMap_eq]
      refine ⟨subset_toMeasurable _ _ hx, ?_⟩
      rw [← nn_gaussMap_eq]
      exact (NormalNumbers.irrational_orbit x hirr hx01 k).2
  · left
    simpa [Irrational] using hirr

/-- **Knopp minorization** on prefix cylinders: for measurable `A`,
`λ(I_w ∩ T^{-(n+1)} A) ≥ λ(A)/2 · λ(I_w)`. -/
theorem cf_cylinder_inter_preimage_ge (n : ℕ) (w : Set.Iic n → ℕ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    cfLebesgue.real A / 2 * cfLebesgue.real (cfCylinder n w) ≤
      cfLebesgue.real (cfCylinder n w ∩ (gaussMap^[n + 1]) ⁻¹' A) := by
  rw [cfLebesgue_real_eq, cfLebesgue_real_eq, cfLebesgue_real_eq, cfCylinder_inter_Ioo]
  by_cases hpos : ∀ a ∈ cfWord n w, 1 ≤ a
  · have h := nn_volume_inter_preimage_ge (cfWord n w) hpos (A ∩ Set.Ioo 0 1)
      (hA.inter measurableSet_Ioo) Set.inter_subset_right
    rw [cfWord_length, nn_gaussMap_eq] at h
    refine h.trans (measureReal_mono ?_ ?_)
    · intro x ⟨hx, hxA⟩
      rw [← cfCylinder_inter_Ioo] at hx
      exact ⟨⟨hx.1, hxA.1⟩, hx.2⟩
    · exact measure_ne_top_of_subset Set.inter_subset_right (by simp [Real.volume_Ioo])
  · rw [measureReal_def (s := NormalNumbers.cfCylinder _),
      volume_cfCylinder_of_zero_digit _ hpos]
    simp only [ENNReal.toReal_zero, mul_zero]
    exact measureReal_nonneg

/-- A.e., later columns failing forces the left column to fail: `T^{-k} F ⊆ F` a.e. -/
theorem cf_ae_failure_of_shift :
    ∀ᵐ x ∂cfLebesgue, ∀ k, gaussMap^[k] x ∈ cfFailure → x ∈ cfFailure := by
  have hrec : ∀ᵐ x ∂cfLebesgue, ∀ j, ∃ᶠ i in atTop, diag (cfQuot (gaussMap^[j] x)) i ≠ 0 :=
    ae_all_iff.2 fun j ↦ cf_ae_comp_gaussMap_iterate j cf_ae_frequently_diag_ne_zero
  have hIoo : ∀ᵐ x ∂cfLebesgue, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hrec, hIoo] with x hx hx01
  have hshift : ∀ j, cfQuot (gaussMap^[j] x) = fun n ↦ cfQuot x (n + j) := fun j ↦
    funext fun n ↦ cfQuot_gaussMap_iterate x ⟨hx01.1.le, hx01.2⟩ j n
  have hstep : ∀ j, (fun n ↦ cfQuot x (n + (j + 1))) ∈ gilbreathFailSeq →
      (fun n ↦ cfQuot x (n + j)) ∈ gilbreathFailSeq := by
    intro j hj
    have heq : (fun k ↦ (fun n ↦ cfQuot x (n + j)) (k + 1)) =
        fun n ↦ cfQuot x (n + (j + 1)) := by
      funext n; simp only; ring_nf
    apply eventually_diag_le_one_of_shift
    · rw [heq]; exact hj
    · rw [heq, ← hshift]; exact hx (j + 1)
  have hdown : ∀ k, (fun n ↦ cfQuot x (n + k)) ∈ gilbreathFailSeq →
      (fun n ↦ cfQuot x (n + 0)) ∈ gilbreathFailSeq := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun h ↦ ih (hstep k h)
  intro k hk
  have h0 := hdown k (by rw [← hshift]; exact hk)
  have he : (fun n ↦ cfQuot x (n + 0)) = cfQuot x := funext fun n ↦ by simp
  show cfQuot x ∈ gilbreathFailSeq
  rw [← he]; exact h0

/-- Conditional minorization of the failure event on every cylinder. -/
theorem cf_cylinder_inter_failure_ge (n : ℕ) (w : Set.Iic n → ℕ) :
    cfLebesgue.real cfFailure / 2 * cfLebesgue.real (cfCylinder n w) ≤
      cfLebesgue.real (cfCylinder n w ∩ cfFailure) := by
  refine (cf_cylinder_inter_preimage_ge n w cfFailure measurableSet_cfFailure).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [cf_ae_failure_of_shift] with x hx
  rintro ⟨hc, hf⟩
  exact ⟨hc, hx (n + 1) hf⟩

/-- **Zero-one law for CF Gilbreath failure.** -/
theorem cf_failure_zero_or_one :
    cfLebesgue cfFailure = 0 ∨ ∀ᵐ x ∂cfLebesgue, x ∈ cfFailure := by
  set F := cfFailure
  set c := cfLebesgue.real F / 2
  have hcond : ∀ n, ∀ᵐ x ∂cfLebesgue,
      c ≤ cfLebesgue[F.indicator (fun _ ↦ (1 : ℝ)) | cfFiltration n] x := by
    intro n
    have h := condExp_indicator_eq_fiber_ratio cfLebesgue (cfPrefix n) (measurable_cfPrefix n)
      F measurableSet_cfFailure
    rw [← cfFiltration_eq_comap_prefix] at h
    filter_upwards [h, ae_fiber_measureReal_ne_zero cfLebesgue (cfPrefix n)] with x hx hne
    rw [hx, le_div_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne))]
    exact cf_cylinder_inter_failure_ge n (cfPrefix n x)
  have hseq : Measurable[⨆ n, cfFiltration n] (fun x : ℝ ↦ cfQuot x) := by
    refine @Measurable.of_eval ℝ ℕ (fun _ ↦ ℕ) (⨆ n, cfFiltration n) _ (fun x ↦ cfQuot x)
      fun j ↦ ?_
    have hj : Measurable[cfFiltration j] (fun x ↦ cfQuot x j) :=
      (Filtration.stronglyAdapted_natural
        (fun n ↦ (measurable_cfQuot n).stronglyMeasurable) j).measurable
    exact hj.mono (le_iSup (fun n ↦ cfFiltration n) j) le_rfl
  have hFm : MeasurableSet[⨆ n, cfFiltration n] F := hseq measurableSet_gilbreathFailSeq
  have hlim := Integrable.tendsto_ae_condExp (ℱ := cfFiltration) (μ := cfLebesgue)
    ((integrable_const (1 : ℝ)).indicator measurableSet_cfFailure)
    (stronglyMeasurable_const.indicator hFm)
  have hge : ∀ᵐ x ∂cfLebesgue, c ≤ F.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [hlim, ae_all_iff.2 hcond] with x hx hc
    exact ge_of_tendsto hx (Eventually.of_forall hc)
  by_cases h0 : cfLebesgue F = 0
  · exact Or.inl h0
  · right
    have hcpos : 0 < c := by
      have : 0 < cfLebesgue.real F := by
        rw [measureReal_def]; exact ENNReal.toReal_pos h0 (measure_ne_top _ _)
      positivity
    filter_upwards [hge] with x hx
    by_contra hxF
    rw [Set.indicator_of_notMem hxF] at hx
    linarith

end
end LeanFormalizations.Gilbreath
