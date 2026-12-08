/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.Basic
import LeanFormalizations.Probability.Gilbreath.CFQuotDef

/-!
# Fidelity and measurability of the CF input

The partial denominators in `cfQuot` obey Gauss-map iteration, including the zero padding
after rational termination. These elementary facts identify the process to which the
conditional probability interface is to be applied.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory

noncomputable section

/-- The Gauss map, with the usual totalized inverse so that zero is fixed. -/
def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹

/-- Removing the first partial denominator passes to the inverse fractional part. -/
theorem cfQuot_succ_eq_inv_fract (x : ℝ) (n : ℕ) :
    cfQuot x (n + 1) = cfQuot (Int.fract x)⁻¹ n := by
  simp only [cfQuot, GenContFract.partDens, Stream'.Seq.map_get?, GenContFract.of_s_succ]

/-- The first quotient is the floor of the inverse fractional part; at integers both sides
are zero, as required by the termination convention of `cfQuot`. -/
theorem cfQuot_zero_eq_inv_fract (x : ℝ) : cfQuot x 0 = ⌊(Int.fract x)⁻¹⌋₊ := by
  by_cases hx : Int.fract x = 0
  · obtain ⟨a, rfl⟩ : ∃ a : ℤ, x = a := ⟨⌊x⌋, eq_of_sub_eq_zero hx⟩
    simp [cfQuot, GenContFract.partDens, GenContFract.of_s_of_int]
  · have h := GenContFract.of_s_head hx
    change (GenContFract.of x).s.get? 0 = _ at h
    simp [cfQuot, GenContFract.partDens, h, ← Int.floor_toNat]

/-- Changing the integer part does not change the sequence of partial denominators. -/
theorem cfQuot_eq_of_fract_eq (x y : ℝ) (h : Int.fract x = Int.fract y) (n : ℕ) :
    cfQuot x n = cfQuot y n := by
  cases n with
  | zero => simp only [cfQuot_zero_eq_inv_fract, h]
  | succ n => simp only [cfQuot_succ_eq_inv_fract, h]

/-- On the unit interval the first digit is the standard CF digit. -/
theorem cfQuot_zero (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cfQuot x 0 = ⌊1 / x⌋₊ := by
  rw [cfQuot_zero_eq_inv_fract, Int.fract_eq_self.mpr hx]
  simp only [one_div]

/-- The CF input shifts under the Gauss map, including terminated expansions. -/
theorem cfQuot_gaussMap (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    cfQuot x (n + 1) = cfQuot (gaussMap x) n := by
  rw [cfQuot_succ_eq_inv_fract, Int.fract_eq_self.mpr hx]
  apply cfQuot_eq_of_fract_eq
  simp [gaussMap]

/-- Identification with the usual Gauss-iterate digit process on the unit interval. -/
theorem cfQuot_eq_gauss_iterate (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    cfQuot x n = ⌊(gaussMap^[n] x)⁻¹⌋₊ := by
  induction n generalizing x with
  | zero => simpa only [Function.iterate_zero_apply, one_div] using cfQuot_zero x hx
  | succ n ih =>
      rw [cfQuot_gaussMap x hx, ih (gaussMap x)
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Function.iterate_succ_apply]

/-- Every quotient is a measurable function of the real input. -/
theorem measurable_cfQuot (n : ℕ) : Measurable (fun x : ℝ ↦ cfQuot x n) := by
  induction n with
  | zero =>
      simp only [cfQuot_zero_eq_inv_fract]
      exact measurable_id.fract.inv.nat_floor
  | succ n ih =>
      simpa only [cfQuot_succ_eq_inv_fract, Function.comp_def, id_eq, Pi.inv_apply]
        using ih.comp measurable_id.fract.inv

end
end LeanFormalizations.Gilbreath
