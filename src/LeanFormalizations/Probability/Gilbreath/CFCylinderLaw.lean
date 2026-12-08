/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CFCylinderBridge
import NormalNumbersCF.CFDigitLaw

/-!
# The classical CF cylinder law, proved

`CFClassicalCylinderBounds` was carried as an explicit literature hypothesis
(Becher--Yuhjtman, Lemma 3(2)).  Here it is **proved** for the digits `cfQuot`,
from the exact cylinder-length formula `|I_w| = 1/(q(q+q'))` (`NormalNumbers.CFCylinder`,
from the `normal-numbers` dependency).

* One digit: with `q = K(w)`, `q' = K(w.dropLast) ≤ q`, appending digit `r` gives
  `|I_{w r}| = 1/((rq+q')((r+1)q+q')) ≥ |I_w| / (2 r (r+1))`.
* Prefixes containing a zero digit consist of rationals (plus points outside `(0,1)`), hence
  are null.
* Tail: summing the atom bound over `r ∈ [k, N)` telescopes to `(1/(2k) - 1/(2N)) |I_w|`;
  let `N → ∞`.

Consequently the T2 reduction no longer depends on any CF literature input: T2 follows from
the failure-path reciprocal mechanism alone (`cf_diag_escapes_of_wordSafe_reciprocal`).
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter Topology

noncomputable section

theorem nn_gaussMap_eq : NormalNumbers.gaussMap = gaussMap := by
  funext x
  by_cases hx : x = 0 <;> simp [NormalNumbers.gaussMap, gaussMap, hx]

/-- The `normal-numbers` Gauss-iterate digit agrees with `cfQuot` on `(0,1)`. -/
theorem cfDigit_eq_cfQuot {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    NormalNumbers.cfDigit x n = cfQuot x n := by
  rw [cfQuot_eq_gauss_iterate x ⟨hx.1.le, hx.2⟩ n, NormalNumbers.cfDigit, nn_gaussMap_eq]

/-- A prefix word `w : Iic n → ℕ` as a list of length `n+1`. -/
def cfWord (n : ℕ) (w : Set.Iic n → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (n + 1) ↦ w ⟨i, Set.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩)

theorem cfWord_length (n : ℕ) (w : Set.Iic n → ℕ) : (cfWord n w).length = n + 1 := by
  simp [cfWord]

theorem cfWord_getD (n : ℕ) (w : Set.Iic n → ℕ) (j : ℕ) (hj : j ≤ n) :
    (cfWord n w).getD j 0 = w ⟨j, hj⟩ := by
  unfold cfWord
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]

theorem cfWord_ne_nil (n : ℕ) (w : Set.Iic n → ℕ) : cfWord n w ≠ [] := by
  rw [← List.length_pos_iff, cfWord_length]; omega

/-- On `(0,1)`, a prefix cylinder is the `normal-numbers` list cylinder. -/
theorem cfCylinder_inter_Ioo (n : ℕ) (w : Set.Iic n → ℕ) :
    cfCylinder n w ∩ Set.Ioo 0 1 = NormalNumbers.cfCylinder (cfWord n w) := by
  ext x
  simp only [Set.mem_inter_iff, cfCylinder, Set.mem_preimage, Set.mem_singleton_iff,
    NormalNumbers.cfCylinder, Set.mem_ofPred_eq, cfWord_length]
  constructor
  · rintro ⟨hw, hx⟩
    refine ⟨hx, fun i hi ↦ ?_⟩
    rw [cfDigit_eq_cfQuot hx, cfWord_getD n w i (by omega), ← hw]
    rfl
  · rintro ⟨hx, hd⟩
    refine ⟨funext fun j ↦ ?_, hx⟩
    have hj : (j : ℕ) ≤ n := j.2
    have := hd j (by omega)
    rw [cfDigit_eq_cfQuot hx, cfWord_getD n w j hj] at this
    exact this

/-- Appending the next digit to a prefix cylinder. -/
theorem cfCylinder_digit_inter_Ioo (n r : ℕ) (w : Set.Iic n → ℕ) :
    cfCylinder n w ∩ {x | cfQuot x (n + 1) = r} ∩ Set.Ioo 0 1 =
      NormalNumbers.cfCylinder (cfWord n w ++ [r]) := by
  ext x
  have hset := Set.ext_iff.1 (cfCylinder_inter_Ioo n w) x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hset ⊢
  simp only [NormalNumbers.cfCylinder, Set.mem_ofPred_eq, List.length_append,
    cfWord_length, List.length_singleton] at hset ⊢
  constructor
  · rintro ⟨⟨hw, hr⟩, hx⟩
    obtain ⟨-, hd⟩ := hset.1 ⟨hw, hx⟩
    refine ⟨hx, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by rw [cfWord_length]; exact hi)]
      exact hd i hi
    · rw [List.getD_append_right _ _ _ _ (by rw [cfWord_length]), cfWord_length,
        Nat.sub_self, cfDigit_eq_cfQuot hx]
      simpa using hr
  · rintro ⟨hx, hd⟩
    have hw := (hset.2 ⟨hx, fun i hi ↦ by
      have := hd i (by omega)
      rwa [List.getD_append _ _ _ _ (by rw [cfWord_length]; exact hi)] at this⟩).1
    refine ⟨⟨hw, ?_⟩, hx⟩
    have := hd (n + 1) (by omega)
    rw [List.getD_append_right _ _ _ _ (by rw [cfWord_length]), cfWord_length,
      Nat.sub_self, cfDigit_eq_cfQuot hx] at this
    simpa using this

theorem cfLebesgue_real_eq (s : Set ℝ) :
    cfLebesgue.real s = volume.real (s ∩ Set.Ioo 0 1) := by
  rw [measureReal_def, measureReal_def, cfLebesgue, Measure.restrict_apply' measurableSet_Ioo]

/-- A list cylinder with a zero digit consists of rationals, hence is Lebesgue-null. -/
theorem volume_cfCylinder_of_zero_digit (L : List ℕ) (h : ¬∀ a ∈ L, 1 ≤ a) :
    volume (NormalNumbers.cfCylinder L) = 0 := by
  apply measure_mono_null _ ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume)
  intro x ⟨hx, hd⟩
  by_contra hirr
  apply h
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := NormalNumbers.one_le_cfDigit x hirr hx i
  rw [hd i hi] at this
  simpa [List.getD_eq_getElem?_getD, hi] using this

/-- The one-digit polynomial inequality behind the minorant. -/
theorem cf_atom_ineq (q q' r : ℝ) (hq : 1 ≤ q) (hq' : 0 ≤ q') (hqq : q' ≤ q) (hr : 1 ≤ r) :
    1 / (2 * r * (r + 1)) * (1 / (q * (q + q'))) ≤
      1 / ((r * q + q') * ((r * q + q') + q)) := by
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    one_mul]
  nlinarith [mul_nonneg hq' (sub_nonneg.2 hqq), mul_nonneg (sub_nonneg.2 hr) (by positivity :
    (0 : ℝ) ≤ q * q'), mul_nonneg (by positivity : (0 : ℝ) ≤ r) (by positivity : (0 : ℝ) ≤ q * q),
    mul_nonneg (sub_nonneg.2 hr) (by positivity : (0 : ℝ) ≤ r * (q * q'))]

/-- Lebesgue one-digit minorant on genuine list cylinders. -/
theorem volume_real_cfCylinder_concat_ge (L : List ℕ) (hL : L ≠ []) (hpos : ∀ a ∈ L, 1 ≤ a)
    (r : ℕ) (hr : 1 ≤ r) :
    cfDigitMinorant r * volume.real (NormalNumbers.cfCylinder L) ≤
      volume.real (NormalNumbers.cfCylinder (L ++ [r])) := by
  have hpos' : ∀ a ∈ L ++ [r], 1 ≤ a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hpos a ha
    · simp at ha; omega
  rw [measureReal_def, measureReal_def, NormalNumbers.volume_cfCylinder L hL hpos,
    NormalNumbers.volume_cfCylinder _ (by simp) hpos', NormalNumbers.cfK_concat L r hL,
    List.dropLast_concat, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  have hq := NormalNumbers.one_le_cfK L hpos
  have hqq := NormalNumbers.cfK_dropLast_le L hpos
  unfold cfDigitMinorant
  push_cast
  exact cf_atom_ineq _ _ _ (by exact_mod_cast hq) (by positivity) (by exact_mod_cast hqq)
    (by exact_mod_cast hr)

/-- **Atom half of the classical cylinder law**, proved. -/
theorem cfClassical_atom (n r : ℕ) (w : Set.Iic n → ℕ) :
    cfDigitMinorant r * cfLebesgue.real (cfCylinder n w) ≤
      cfLebesgue.real (cfCylinder n w ∩ {x | cfQuot x (n + 1) = r}) := by
  rw [cfLebesgue_real_eq, cfLebesgue_real_eq, cfCylinder_inter_Ioo,
    cfCylinder_digit_inter_Ioo]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [cfDigitMinorant]
  by_cases hpos : ∀ a ∈ cfWord n w, 1 ≤ a
  · exact volume_real_cfCylinder_concat_ge _ (cfWord_ne_nil n w) hpos r hr
  · rw [measureReal_def, volume_cfCylinder_of_zero_digit _ hpos]
    simp

/-- The minorants over `[k, N)` telescope. -/
theorem sum_cfDigitMinorant_Ico (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : k ≤ N) :
    ∑ r ∈ Finset.Ico k N, cfDigitMinorant r = 1 / 2 / k - 1 / 2 / N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hkN ih =>
      rw [Finset.sum_Ico_succ_top hkN, ih]
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast hk.trans hkN
      unfold cfDigitMinorant
      push_cast
      field_simp
      ring

/-- **Tail half of the classical cylinder law**, proved from the atom half. -/
theorem cfClassical_tail (n k : ℕ) (hk : 1 ≤ k) (w : Set.Iic n → ℕ) :
    (1 / 2 / k) * cfLebesgue.real (cfCylinder n w) ≤
      cfLebesgue.real (cfCylinder n w ∩ {x | k ≤ cfQuot x (n + 1)}) := by
  set C := cfCylinder n w
  set T := cfLebesgue.real (C ∩ {x | k ≤ cfQuot x (n + 1)})
  have hmeas : ∀ r : ℕ, MeasurableSet (C ∩ {x | cfQuot x (n + 1) = r}) := fun r ↦
    (measurableSet_cfCylinder n w).inter ((measurable_cfQuot _) (measurableSet_singleton r))
  have hbound : ∀ N, k ≤ N → (1 / 2 / k - 1 / 2 / N) * cfLebesgue.real C ≤ T := by
    intro N hN
    rw [← sum_cfDigitMinorant_Ico k hk N hN, Finset.sum_mul]
    calc ∑ r ∈ Finset.Ico k N, cfDigitMinorant r * cfLebesgue.real C
        ≤ ∑ r ∈ Finset.Ico k N, cfLebesgue.real (C ∩ {x | cfQuot x (n + 1) = r}) :=
          Finset.sum_le_sum fun r _ ↦ cfClassical_atom n r w
      _ = cfLebesgue.real (⋃ r ∈ Finset.Ico k N, C ∩ {x | cfQuot x (n + 1) = r}) := by
          rw [measureReal_biUnion_finset _ (fun r _ ↦ hmeas r)]
          intro r _ s _ hrs
          refine Set.disjoint_left.2 fun x hx hy ↦ hrs ?_
          exact hx.2.symm.trans hy.2
      _ ≤ T := by
          refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _)
          simp only [Set.mem_iUnion, Finset.mem_Ico] at hx
          obtain ⟨r, ⟨hkr, -⟩, hxC, hxr⟩ := hx
          exact ⟨hxC, by simp only [Set.mem_ofPred_eq] at hxr ⊢; omega⟩
  have hlim : Tendsto (fun N : ℕ ↦ (1 / 2 / k - 1 / 2 / N) * cfLebesgue.real C) atTop
      (𝓝 ((1 / 2 / k - 0) * cfLebesgue.real C)) :=
    (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))).mul_const _
  rw [sub_zero] at hlim
  exact le_of_tendsto hlim ((eventually_ge_atTop k).mono hbound)

/-- **The classical CF cylinder law is a theorem**, no longer a literature hypothesis. -/
theorem cfClassicalCylinderBounds : CFClassicalCylinderBounds where
  tail n k hk w := cfClassical_tail n k hk w
  atom n r w := cfClassical_atom n r w

/-- Unconditional conditional-tail and atom minorants for the actual CF digits under
Lebesgue measure on `(0,1)`. -/
theorem cf_conditionalBounds :
    CFConditionalTailBound (1 / 2) ∧ CFConditionalAtomBound cfDigitMinorant :=
  cfClassicalCylinderBounds.conditionalBounds

/-- Unconditionally: on a.e. failure path, every fixed word of positive digits is
eventually safe. -/
theorem cf_ae_noEscape_wordRunSafe :
    ∀ᵐ x ∂cfLebesgue,
      (¬∃ᶠ n in atTop, diag (cfQuot x) n ∉ ({0, 1} : Set ℕ)) →
      ∀ w : List ℕ, (∀ r ∈ w, 1 ≤ r) → WordRunSafe (cfQuot x) w :=
  cf_ae_noEscape_wordRunSafe_of_classicalCylinderBounds cfClassicalCylinderBounds

/-- **T2 reduced to the failure-path reciprocal mechanism alone.** No CF literature input
remains: the only premise is the (T1-shared) divergence of `∑ 1/(S n + 2)` on failure paths,
which may use eventual safety of every fixed positive word. -/
theorem cf_diag_escapes_of_wordSafe_reciprocal
    (hrecip : ∀ᵐ x ∂cfLebesgue,
      (¬∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ)) →
      (∀ w : List ℕ, (∀ r ∈ w, 0 < cfDigitMinorant r) → WordRunSafe (cfQuot x) w) →
        ¬Summable (fun n ↦ (1 : ℝ) / (antidiag (cfQuot x) n + 2))) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) :=
  cf_diag_escapes_of_cylinderBounds_wordSafe_reciprocal (1 / 2) (by norm_num) cfDigitMinorant
    cfClassicalCylinderBounds hrecip

end
end LeanFormalizations.Gilbreath
