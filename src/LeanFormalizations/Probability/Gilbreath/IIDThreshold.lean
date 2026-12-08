/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.StatementCHT
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# The i.i.d. envelope threshold is exactly linear

For i.i.d. natural inputs whose law has two adjacent atoms:

* `iid_eventually_binary_of_linearEnvelope`: an almost sure eventual envelope
  `X n ≤ C * n`, for any constant `C`, forces finite mean (second
  Borel–Cantelli), hence an eventually binary diagonal (the unconditional
  dichotomy).  No smallness of `C` is needed, unlike CHT Theorem 1.3.
* `exists_iid_superlinear_escape`: for every `h → ∞`, however slowly, one law
  with positive mass at `0` and `1` has inputs eventually below `n * h n`
  almost surely and a diagonal that leaves `{0, 1}` infinitely often almost
  surely.  The law has atoms at sparse positions `t k` with mass about
  `1 / (4 t k)`: infinite mean, yet `∑ P(X > n h n) < ∞` because `h ≥ 2^k`
  on the indices that can reach `t k`.  Escape is the infinite-mean
  theorem.

So among i.i.d. laws satisfying CHT's separation hypothesis, linear envelopes
always stabilize and every superlinear envelope admits failure.
-/

namespace LeanFormalizations.Gilbreath

universe u

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section

/-! ### Linear envelopes force finite mean -/

/-- Repeating each term of an antitone summable sequence `m` times keeps it
summable. -/
theorem summable_comp_div_of_antitone (f : ℕ → ℝ) (hf : Antitone f) (hs : Summable f)
    (m : ℕ) [NeZero m] : Summable (fun k ↦ f (k / m)) := by
  have ha : Antitone (fun n ↦ f (n / m)) :=
    hf.comp_monotone (fun _ _ h ↦ Nat.div_le_div_right h)
  apply (summable_indicator_mod_iff ha (0 : ZMod m)).mp
  have hs' : Summable (fun n ↦ f ((m * n + 0) / m)) := by
    simpa only [Nat.add_zero, Nat.mul_div_right _ (NeZero.pos m)] using hs
  simpa only [Nat.cast_zero] using
    (summable_indicator_mod_iff_summable m 0 (fun n ↦ f (n / m))).mpr hs'

/-- Preimages of fixed sets under independent inputs are independent events. -/
theorem iIndepSet_preimage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℕ) (hindep : iIndepFun X μ) (B : ℕ → Set ℕ) :
    iIndepSet (fun n ↦ X n ⁻¹' B n) μ := by
  rw [iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).1 hindep) (fun n ↦ ?_)
  refine MeasurableSpace.generateFrom_le ?_
  intro t ht
  rw [Set.mem_singleton_iff] at ht
  subst ht
  exact ⟨B n, MeasurableSet.of_discrete, rfl⟩

/-- **A linear envelope forces finite mean.**  If i.i.d. natural inputs are
almost surely eventually at most `C * n`, their survival probabilities are
summable.  This is the second Borel–Cantelli lemma. -/
theorem summable_natTail_of_linearEnvelope
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (C : ℕ) (henv : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ C * n) :
    Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}) := by
  set m := C + 1 with hm
  have henv' : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ m * n := by
    filter_upwards [henv] with ω hω
    exact hω.mono (fun n hn ↦ hn.trans (Nat.mul_le_mul_right n (Nat.le_succ C)))
  set T : ℕ → ℝ := fun k ↦ μ.real {ω | k ≤ X 0 ω} with hT
  have hTanti : Antitone T := by
    intro a b hab
    exact measureReal_mono (fun ω (hω : b ≤ X 0 ω) ↦ hab.trans hω) (measure_ne_top _ _)
  have hTnn : ∀ k, 0 ≤ T k := fun _ ↦ measureReal_nonneg
  set s : ℕ → Set Ω := fun n ↦ X n ⁻¹' {x | m * n + 1 ≤ x} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n ↦ hX n MeasurableSet.of_discrete
  have hμs : ∀ n, μ (s n) = μ {ω | m * n + 1 ≤ X 0 ω} := fun n ↦
    (hident n).measure_mem_eq (MeasurableSet.of_discrete (s := {x : ℕ | m * n + 1 ≤ x}))
  -- The exceedance events are almost surely eventually avoided.
  have hlim : μ (limsup s atTop) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [henv'] with ω hω hmem
    rw [mem_limsup_iff_frequently_mem] at hmem
    obtain ⟨n, h1, h2⟩ := (hmem.and_eventually hω).exists
    have h1' : m * n + 1 ≤ X n ω := h1
    omega
  by_contra hns
  have hsum : (∑' n, μ (s n)) = ∞ := by
    by_contra hfin
    apply hns
    have hg : Summable (fun n ↦ T (m * n + 1)) := by
      refine (ENNReal.summable_toReal hfin).congr (fun n ↦ ?_)
      rw [hμs n]
      rfl
    have hganti : Antitone (fun n ↦ T (m * n + 1)) := fun a b hab ↦
      hTanti (Nat.add_le_add_right (Nat.mul_le_mul_left m hab) 1)
    have hspread := summable_comp_div_of_antitone _ hganti hg m
    have hshift : Summable (fun k ↦ T (k + m)) := by
      refine hspread.of_nonneg_of_le (fun k ↦ hTnn _) (fun k ↦ hTanti ?_)
      have := Nat.div_mul_le_self k m
      have hm1 : 1 ≤ m := Nat.succ_pos C
      nlinarith [Nat.mul_comm m (k / m)]
    exact (summable_nat_add_iff m).1 hshift
  have h1 := measure_limsup_eq_one hsm (iIndepSet_preimage X hindep _) hsum
  rw [hlim] at h1
  exact zero_ne_one h1

/-- **Linear envelopes stabilize i.i.d. laws.**  For i.i.d. inputs
with two adjacent atoms and an almost sure eventual envelope `C * n`, with
any constant `C`, the diagonal is almost surely eventually binary.  CHT
Theorem 1.3 needs a small slope; for identical laws every slope works. -/
theorem iid_eventually_binary_of_linearEnvelope
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1})
    (C : ℕ) (henv : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ C * n) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ) :=
  (iid_ae_eventually_binary_iff_finiteMean_unconditional μ X hX hindep hident hadj).2
    (summable_natTail_of_linearEnvelope μ X hX hindep hident C henv)

/-! ### A law below every superlinear envelope -/

/-- The first index beyond which `h ≥ 2^k` (zero if there is none). -/
def superlinearCut (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  open Classical in
  if hk : ∃ N, ∀ n, N ≤ n → 2 ^ k ≤ h n then Classical.choose hk else 0

theorem pow_le_of_superlinearCut_le {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) {k n : ℕ}
    (hn : superlinearCut h k ≤ n) : 2 ^ k ≤ h n := by
  have hk : ∃ N, ∀ n, N ≤ n → 2 ^ k ≤ h n :=
    eventually_atTop.1 (tendsto_atTop.1 hh (2 ^ k))
  unfold superlinearCut at hn
  rw [dite_eq_left hk] at hn
  exact Classical.choose_spec hk n hn

/-- Atom positions: `t k = 2^(k+2) * (N k + 1)`. -/
def superlinearAtom (h : ℕ → ℕ) (k : ℕ) : ℕ := 2 ^ (k + 2) * (superlinearCut h k + 1)

/-- Atom masses: `1 / (4 t k)`, written as a product of two reciprocals. -/
def superlinearMass (h : ℕ → ℕ) (k : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (k + 2))⁻¹ * ((4 * (superlinearCut h k + 1) : ℕ) : ℝ≥0∞)⁻¹

/-- Total mass of the sparse atoms. -/
def superlinearTotal (h : ℕ → ℕ) : ℝ≥0∞ := ∑' k, superlinearMass h k

/-- The law: the sparse atoms, and the remaining mass split between `0` and `1`. -/
def superlinearLaw (h : ℕ → ℕ) : Measure ℕ :=
  ((1 - superlinearTotal h) / 2) • Measure.dirac 0 +
    ((1 - superlinearTotal h) / 2) • Measure.dirac 1 +
    Measure.sum (fun k ↦ superlinearMass h k • Measure.dirac (superlinearAtom h k))

theorem superlinearMass_le (h : ℕ → ℕ) (k : ℕ) :
    superlinearMass h k ≤ ((2 : ℝ≥0∞) ^ (k + 2))⁻¹ := by
  unfold superlinearMass
  refine mul_le_of_le_one_right' ?_
  apply ENNReal.inv_le_one.2
  exact_mod_cast (show 1 ≤ 4 * (superlinearCut h k + 1) by omega)

theorem superlinearTotal_le (h : ℕ → ℕ) : superlinearTotal h ≤ 2⁻¹ := by
  calc superlinearTotal h ≤ ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (k + 2))⁻¹ :=
        tsum_le_tsum (superlinearMass_le h)
    _ = ∑' k : ℕ, 4⁻¹ * (2⁻¹) ^ k := by
        congr 1
        ext k
        rw [ENNReal.inv_pow, pow_add, mul_comm]
        congr 1
        rw [← ENNReal.inv_pow]
        norm_num
    _ = 2⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        rw [← ENNReal.div_eq_inv_mul]
        norm_num [ENNReal.div_eq_inv_mul]
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
          mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

theorem superlinearTotal_lt_one (h : ℕ → ℕ) : superlinearTotal h < 1 :=
  (superlinearTotal_le h).trans_lt (by norm_num)

theorem superlinearLaw_apply (h : ℕ → ℕ) (A : Set ℕ) :
    superlinearLaw h A =
      (1 - superlinearTotal h) / 2 * A.indicator 1 0 +
        (1 - superlinearTotal h) / 2 * A.indicator 1 1 +
        ∑' k, superlinearMass h k * A.indicator 1 (superlinearAtom h k) := by
  simp only [superlinearLaw, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete),
    Measure.sum_apply _ (MeasurableSet.of_discrete)]

instance isProbabilityMeasure_superlinearLaw (h : ℕ → ℕ) :
    IsProbabilityMeasure (superlinearLaw h) := by
  constructor
  rw [superlinearLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [ENNReal.add_halves, ← superlinearTotal,
    tsub_add_cancel_of_le (superlinearTotal_lt_one h).le]

theorem superlinearLaw_atom_pos (h : ℕ → ℕ) (x : ℕ) (hx : x ≤ 1) :
    0 < superlinearLaw h {x} := by
  have hpos : 0 < (1 - superlinearTotal h) / 2 :=
    ENNReal.div_pos (tsub_pos_of_lt (superlinearTotal_lt_one h)).ne' (by simp)
  rw [superlinearLaw_apply]
  interval_cases x
  · refine lt_of_lt_of_le ?_ (le_add_right (le_add_right le_rfl))
    simpa using hpos
  · refine lt_of_lt_of_le ?_ (le_add_right (le_add_left le_rfl))
    simpa using hpos

/-- Counting the indices below a bound. -/
theorem tsum_ite_lt (M : ℕ) : ∑' n : ℕ, (if n < M then (1 : ℝ≥0∞) else 0) = M := by
  rw [tsum_eq_sum (s := Finset.range M) (fun n hn ↦ by
    rw [Finset.mem_range] at hn
    simp [hn])]
  rw [Finset.sum_congr rfl (fun n hn ↦ ite_eq_left (Finset.mem_range.1 hn))]
  simp

/-- **Infinite mean.**  Each atom contributes a quarter to the summed tails. -/
theorem superlinearLaw_tsum_tail (h : ℕ → ℕ) :
    ∑' k : ℕ, superlinearLaw h {x | k ≤ x} = ∞ := by
  have hatom : ∀ j, superlinearMass h j * (superlinearAtom h j : ℝ≥0∞) = 4⁻¹ := by
    intro j
    unfold superlinearMass superlinearAtom
    push_cast
    have h2 : ((2 : ℝ≥0∞) ^ (j + 2)) ≠ 0 := by simp
    have h2' : ((2 : ℝ≥0∞) ^ (j + 2)) ≠ ∞ := by simp
    have hc : ((superlinearCut h j : ℝ≥0∞) + 1) ≠ 0 := by simp
    have hc' : ((superlinearCut h j : ℝ≥0∞) + 1) ≠ ∞ := by simp
    rw [ENNReal.mul_inv (by simp) (by simp)]
    calc (2 ^ (j + 2))⁻¹ * (4⁻¹ * ((superlinearCut h j : ℝ≥0∞) + 1)⁻¹) *
          (2 ^ (j + 2) * ((superlinearCut h j : ℝ≥0∞) + 1))
        = 4⁻¹ * (((2 : ℝ≥0∞) ^ (j + 2))⁻¹ * 2 ^ (j + 2)) *
            (((superlinearCut h j : ℝ≥0∞) + 1)⁻¹ * ((superlinearCut h j : ℝ≥0∞) + 1)) := by
          ring
      _ = 4⁻¹ := by
          rw [ENNReal.inv_mul_cancel h2 h2', ENNReal.inv_mul_cancel hc hc', mul_one, mul_one]
  have hlow : ∀ j, (4 : ℝ≥0∞)⁻¹ ≤
      ∑' k : ℕ, superlinearMass h j * {x : ℕ | k ≤ x}.indicator 1 (superlinearAtom h j) := by
    intro j
    rw [← hatom j]
    calc superlinearMass h j * (superlinearAtom h j : ℝ≥0∞)
        = ∑ k ∈ Finset.range (superlinearAtom h j),
            superlinearMass h j * {x : ℕ | k ≤ x}.indicator 1 (superlinearAtom h j) := by
          rw [Finset.sum_congr rfl (fun k hk ↦ by
            rw [Set.indicator_of_mem (show superlinearAtom h j ∈ {x : ℕ | k ≤ x} from
              (Finset.mem_range.1 hk).le)])]
          simp [mul_comm]
      _ ≤ _ := sum_le_tsum _
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞) = ∑' _ : ℕ, (4 : ℝ≥0∞)⁻¹ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    _ ≤ ∑' j : ℕ, ∑' k : ℕ,
          superlinearMass h j * {x : ℕ | k ≤ x}.indicator 1 (superlinearAtom h j) :=
        tsum_le_tsum hlow
    _ = ∑' k : ℕ, ∑' j : ℕ,
          superlinearMass h j * {x : ℕ | k ≤ x}.indicator 1 (superlinearAtom h j) :=
        tsum_comm
    _ ≤ ∑' k : ℕ, superlinearLaw h {x | k ≤ x} := by
        refine tsum_le_tsum (fun k ↦ ?_)
        rw [superlinearLaw_apply]
        exact le_add_left le_rfl

/-- **Summable exceedances.**  The law exceeds `n * h n` with summable
probabilities: an atom `t j` is reachable only from indices `n < 4 (N j + 1)`. -/
theorem superlinearLaw_tsum_exceed (h : ℕ → ℕ) (hh : Tendsto h atTop atTop) :
    ∑' n : ℕ, superlinearLaw h {x | n * h n < x} ≠ ∞ := by
  -- the atom at one
  have hone : ∀ n, {x : ℕ | n * h n < x}.indicator (1 : ℕ → ℝ≥0∞) 1 ≤
      if n < superlinearCut h 0 + 1 then 1 else 0 := by
    intro n
    by_cases hn : n < superlinearCut h 0 + 1
    · rw [ite_eq_left hn]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) 1
    · rw [ite_eq_right hn, Set.indicator_of_notMem]
      have hh0 := pow_le_of_superlinearCut_le hh (k := 0) (n := n) (by omega)
      simp only [pow_zero] at hh0
      simp only [Set.mem_ofPred_eq, not_lt]
      have : 1 ≤ n := by omega
      nlinarith
  have hzero : ∀ n, {x : ℕ | n * h n < x}.indicator (1 : ℕ → ℝ≥0∞) 0 = 0 := by
    intro n
    exact Set.indicator_of_notMem (by simp) _
  -- the sparse atoms
  have hreach : ∀ j n, {x : ℕ | n * h n < x}.indicator (1 : ℕ → ℝ≥0∞) (superlinearAtom h j) ≤
      if n < 4 * (superlinearCut h j + 1) then 1 else 0 := by
    intro j n
    by_cases hn : n < 4 * (superlinearCut h j + 1)
    · rw [ite_eq_left hn]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
    · rw [ite_eq_right hn, Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq, not_lt]
      have hhn := pow_le_of_superlinearCut_le hh (k := j) (n := n) (by omega)
      unfold superlinearAtom
      have h4 : 4 * (superlinearCut h j + 1) ≤ n := by omega
      calc 2 ^ (j + 2) * (superlinearCut h j + 1) = (4 * (superlinearCut h j + 1)) * 2 ^ j := by
            rw [pow_add]; ring
        _ ≤ n * h n := Nat.mul_le_mul h4 hhn
  have hjsum : ∀ j, ∑' n : ℕ, superlinearMass h j *
      {x : ℕ | n * h n < x}.indicator (1 : ℕ → ℝ≥0∞) (superlinearAtom h j) ≤
        ((2 : ℝ≥0∞) ^ (j + 2))⁻¹ := by
    intro j
    rw [ENNReal.tsum_mul_left]
    calc superlinearMass h j * ∑' n : ℕ,
          {x : ℕ | n * h n < x}.indicator (1 : ℕ → ℝ≥0∞) (superlinearAtom h j)
        ≤ superlinearMass h j * ((4 * (superlinearCut h j + 1) : ℕ) : ℝ≥0∞) := by
          gcongr
          rw [← tsum_ite_lt]
          exact tsum_le_tsum (hreach j)
      _ = ((2 : ℝ≥0∞) ^ (j + 2))⁻¹ := by
          unfold superlinearMass
          rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega))
            (ENNReal.natCast_ne_top _), mul_one]
  have hbound : ∑' n : ℕ, superlinearLaw h {x | n * h n < x} ≤
      (1 - superlinearTotal h) / 2 * (superlinearCut h 0 + 1 : ℕ) + 2⁻¹ := by
    simp_rw [superlinearLaw_apply, hzero, mul_zero, zero_add]
    rw [tsum_add, ENNReal.tsum_mul_left]
    gcongr
    · rw [← tsum_ite_lt]
      exact tsum_le_tsum hone
    · rw [tsum_comm]
      calc ∑' j : ℕ, ∑' n : ℕ, superlinearMass h j *
            {x : ℕ | n * h n < x}.indicator (1 : ℕ → ℝ≥0∞) (superlinearAtom h j)
          ≤ ∑' j : ℕ, ((2 : ℝ≥0∞) ^ (j + 2))⁻¹ := tsum_le_tsum hjsum
        _ = ∑' j : ℕ, 4⁻¹ * (2⁻¹) ^ j := by
            congr 1
            ext k
            rw [ENNReal.inv_pow, pow_add, mul_comm]
            congr 1
            rw [← ENNReal.inv_pow]
            norm_num
        _ = 2⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
              mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  refine ne_top_of_le_ne_top ?_ hbound
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ?_ (by simp), by simp⟩
  exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (by simp)

/-- **Escape below every superlinear envelope, for i.i.d. inputs.**
For every `h → ∞` there is one law on `ℕ` with positive mass at `0` and `1`
such that i.i.d. inputs with this law are almost surely eventually at most
`n * h n`, and their diagonal almost surely leaves `{0, 1}` infinitely often.
The adjacent atoms give CHT's separation hypothesis
(`prob_twoSeparated_le_of_adjacent`).  Together with
`iid_eventually_binary_of_linearEnvelope`, the envelope threshold for i.i.d.
laws is exactly linear. -/
theorem exists_iid_superlinear_escape (h : ℕ → ℕ) (hh : Tendsto h atTop atTop) :
    ∃ p : Measure ℕ, IsProbabilityMeasure p ∧ 0 < p {0} ∧ 0 < p {1} ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → ℕ), (∀ n, Measurable (X n)) → iIndepFun X μ →
        (∀ n, μ.map (X n) = p) →
        (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ n * h n) ∧
        ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  refine ⟨superlinearLaw h, inferInstance, superlinearLaw_atom_pos h 0 (by norm_num),
    superlinearLaw_atom_pos h 1 le_rfl, ?_⟩
  intro Ω _ μ _ X hX hindep hmap
  have hpre : ∀ n (A : Set ℕ), μ (X n ⁻¹' A) = superlinearLaw h A := fun n A ↦ by
    rw [← hmap n, Measure.map_apply (hX n) MeasurableSet.of_discrete]
  have hident : ∀ n, IdentDistrib (X n) (X 0) μ μ := fun n ↦
    ⟨(hX n).aemeasurable, (hX 0).aemeasurable, by rw [hmap n, hmap 0]⟩
  constructor
  · have hs : ∑' n : ℕ, μ (X n ⁻¹' {x | n * h n < x}) ≠ ∞ := by
      simp_rw [hpre]
      exact superlinearLaw_tsum_exceed h hh
    filter_upwards [ae_eventually_notMem hs] with ω hω
    exact hω.mono (fun n hn ↦ not_lt.1 hn)
  · apply infiniteMean_diag_escapes_infinitelyOften μ X hX hindep hident
    intro hsum
    have hfin := hsum.tsum_ofReal_ne_top
    apply hfin
    have heq : ∀ k : ℕ, ENNReal.ofReal (μ.real {ω | k ≤ X 0 ω}) =
        superlinearLaw h {x | k ≤ x} := by
      intro k
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact hpre 0 {x | k ≤ x}
    simp_rw [heq]
    exact superlinearLaw_tsum_tail h

/-- The canonical i.i.d. process with the superlinear law exists: coordinates
of the infinite product. -/
theorem superlinearLaw_process (h : ℕ → ℕ) :
    (∀ n, Measurable (fun ω : ℕ → ℕ ↦ ω n)) ∧
      iIndepFun (fun n (ω : ℕ → ℕ) ↦ ω n) (Measure.infinitePi (fun _ : ℕ ↦ superlinearLaw h)) ∧
      ∀ n, (Measure.infinitePi (fun _ : ℕ ↦ superlinearLaw h)).map (fun ω ↦ ω n) =
        superlinearLaw h :=
  ⟨fun n ↦ measurable_pi_apply n,
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id),
    fun n ↦ Measure.infinitePi_map_eval _ n⟩

/-! ### The threshold as one statement -/

/-- **Envelope escape for i.i.d. laws.**  Some law on `ℕ` with positive mass at
`0` and `1` (so CHT's separation hypothesis holds) makes every i.i.d. sequence
with that law almost surely eventually at most `g n`, with a diagonal that
almost surely leaves `{0, 1}` infinitely often. -/
def IIDEnvelopeEscape (g : ℕ → ℕ) : Prop :=
  ∃ p : Measure ℕ, IsProbabilityMeasure p ∧ 0 < p {0} ∧ 0 < p {1} ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℕ), (∀ n, Measurable (X n)) → iIndepFun X μ →
      (∀ n, μ.map (X n) = p) →
      (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ g n) ∧
      ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)

/-- **Every superlinear envelope admits i.i.d. escape.** -/
theorem iidEnvelopeEscape_superlinear (h : ℕ → ℕ) (hh : Tendsto h atTop atTop) :
    IIDEnvelopeEscape.{u} (fun n ↦ n * h n) :=
  exists_iid_superlinear_escape h hh

/-- **No linear envelope admits i.i.d. escape.**  The canonical
product process of any candidate law is eventually binary by
`iid_eventually_binary_of_linearEnvelope`, contradicting its escapes.
Stated in universe `0` (`IIDEnvelopeEscape.{0}`, so `Ω : Type`): the canonical product
process lives on `ℕ → ℕ`.  Since `IIDEnvelopeEscape` is a statement about every realization,
the positive result `iidEnvelopeEscape_superlinear` is universe-polymorphic. -/
theorem not_iidEnvelopeEscape_linear (C : ℕ) : ¬IIDEnvelopeEscape.{0} (fun n ↦ C * n) := by
  rintro ⟨p, hp, h0, h1, hall⟩
  set μ := Measure.infinitePi (fun _ : ℕ ↦ p)
  have hX : ∀ n, Measurable (fun ω : ℕ → ℕ ↦ ω n) := fun n ↦ measurable_pi_apply n
  have hindep : iIndepFun (fun n (ω : ℕ → ℕ) ↦ ω n) μ :=
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id)
  have hmap : ∀ n, μ.map (fun ω : ℕ → ℕ ↦ ω n) = p := fun n ↦ Measure.infinitePi_map_eval _ n
  obtain ⟨henv, hesc⟩ := hall μ (fun n ω ↦ ω n) hX hindep hmap
  have hident : ∀ n, IdentDistrib (fun ω : ℕ → ℕ ↦ ω n) (fun ω ↦ ω 0) μ μ := fun n ↦
    ⟨(hX n).aemeasurable, (hX 0).aemeasurable, by rw [hmap n, hmap 0]⟩
  have hatom : ∀ x : ℕ, μ.real {ω | ω 0 = x} = p.real {x} := fun x ↦ by
    rw [measureReal_def, measureReal_def, ← hmap 0,
      Measure.map_apply (hX 0) MeasurableSet.of_discrete]
    rfl
  have hadj : ∃ k, 0 < μ.real {ω | ω 0 = k} ∧ 0 < μ.real {ω | ω 0 = k + 1} := by
    refine ⟨0, ?_, ?_⟩
    · rw [hatom]
      exact ENNReal.toReal_pos h0.ne' (measure_ne_top _ _)
    · rw [hatom]
      exact ENNReal.toReal_pos h1.ne' (measure_ne_top _ _)
  have hbin := iid_eventually_binary_of_linearEnvelope μ (fun n ω ↦ ω n) hX hindep hident
    hadj C henv
  obtain ⟨ω, hb, he⟩ := (hbin.and hesc).exists
  obtain ⟨n, hn1, hn2⟩ := (he.and_eventually hb).exists
  exact hn1 hn2

end

end LeanFormalizations.Gilbreath
