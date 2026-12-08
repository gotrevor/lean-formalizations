/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.TentChain

/-!
# The shared crux as one open node

`cf_T2_iff_unsafeMass` reduces T2, with no loss, to a.e. divergence of the unsafe first-digit
masses.  The only property of the CF process that the reduction uses is that its next-digit
conditional law is pinned, from both sides, to `γ(t) = 1/(t(t+1))` within factor `2`.

`GaussComparableUnsafeDivergence` (open) asserts unsafe-mass divergence for **every** adapted
`ℕ`-valued process in that two-sided class.  It contains the i.i.d. `γ`-law (a T1 instance)
and the CF digits; `cf_diag_escapes_of_gaussComparable` proves T2 from it.  This is the
interface with the i.i.d. setting: a T1 mechanism that only uses two-sided comparable conditional
laws proves this node and therefore T2.

Status: open conjecture.  It may be strictly stronger than T2, since the class allows
adversarial past-dependence within the factor-`4` band.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory Filter ProbabilityTheory

noncomputable section

/-- Next inputs that would make the diagonal entry at `m+1` escape `{0,1}`. -/
def unsafeSet (a : ℕ → ℕ) (m : ℕ) : Set ℕ :=
  {t | 2 ≤ diag (Function.update a (m + 1) t) (m + 1)}

/-- Their `γ`-mass, `γ(t) = 1/(t(t+1))`. -/
def unsafeMass (a : ℕ → ℕ) (m : ℕ) : ℝ := ∑' t : unsafeSet a m, cfGauss1 t

theorem cfUnsafeMass_eq_unsafeMass (x : ℝ) (m : ℕ) :
    cfUnsafeMass x m = unsafeMass (cfQuot x) m := by
  have h : ∀ t, cfAlt x m t = Function.update (cfQuot x) (m + 1) t := by
    intro t
    funext j
    simp only [cfAlt, Function.update_apply]
  have hs : cfUnsafe x m = unsafeSet (cfQuot x) m := by
    ext t
    simp only [cfUnsafe, unsafeSet, Set.mem_ofPred_eq, h]
  unfold cfUnsafeMass unsafeMass
  rw [hs]

/-- Time-uniform majorant for conditional atom probabilities. -/
def ConditionalAtomUpperBound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ n r : ℕ, ∀ᵐ ω ∂μ,
    μ[({ω | X (n + 1) ω = r}).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ≤ q r

/-- **Open node (the shared crux, uniform form).**  Every adapted process whose next-input
conditional law lies between `γ/2` and `2γ` has a.s. non-summable unsafe masses. -/
def GaussComparableUnsafeDivergence : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)),
    ConditionalAtomLowerBound μ (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X
      (fun t ↦ cfGauss1 t / 2) →
    ConditionalAtomUpperBound μ (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X
      (fun t ↦ 2 * cfGauss1 t) →
    ∀ᵐ ω ∂μ, ¬Summable (unsafeMass (fun j ↦ X j ω))

/-- The CF digits satisfy the two-sided conditional upper bound. -/
theorem cf_conditionalAtomUpper :
    ConditionalAtomUpperBound cfLebesgue cfFiltration (fun n x ↦ cfQuot x n)
      (fun t ↦ 2 * cfGauss1 t) := by
  intro n r
  have h := condExp_indicator_eq_fiber_ratio cfLebesgue (cfPrefix n) (measurable_cfPrefix n)
    {x | cfQuot x (n + 1) = r} ((measurable_cfQuot _) (measurableSet_singleton r))
  rw [← cfFiltration_eq_comap_prefix] at h
  filter_upwards [h] with x hx
  rw [hx]
  exact div_le_of_le_mul₀ measureReal_nonneg (by have := cfGauss1_nonneg r; positivity)
    (cf_atom_upper n r (cfPrefix n x))

/-- The CF digits satisfy the two-sided conditional lower bound. -/
theorem cf_conditionalAtomLower :
    ConditionalAtomLowerBound cfLebesgue cfFiltration (fun n x ↦ cfQuot x n)
      (fun t ↦ cfGauss1 t / 2) := by
  have h := cf_conditionalBounds.2
  have he : cfDigitMinorant = fun t ↦ cfGauss1 t / 2 := funext cfDigitMinorant_eq
  rw [he] at h
  exact h

/-- **T2 from the uniform crux.** -/
theorem cf_diag_escapes_of_gaussComparable (h : GaussComparableUnsafeDivergence) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ i in atTop, diag (cfQuot x) i ∉ ({0, 1} : Set ℕ) := by
  rw [cf_T2_iff_unsafeMass]
  have hc := h ℝ cfLebesgue (fun n x ↦ cfQuot x n) measurable_cfQuot
    cf_conditionalAtomLower cf_conditionalAtomUpper
  filter_upwards [hc] with x hx
  rw [show cfUnsafeMass x = unsafeMass (cfQuot x) from funext (cfUnsafeMass_eq_unsafeMass x)]
  exact hx

end
end LeanFormalizations.Gilbreath
