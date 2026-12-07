/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.Basic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Probabilistic reduction to reciprocal antidiagonal mass

This file isolates the probabilistic part of the heavy-tail argument.  The event that the next
input exceeds the current antidiagonal sum by at least two forces a diagonal escape.  Since the
threshold is measurable with respect to the past and the next input is independent of that past,
its conditional probability is bounded below by the heavy-tail estimate at the random threshold.
Lévy's conditional Borel–Cantelli lemma then reduces infinitely many escapes to divergence of
the reciprocal antidiagonal series.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- The antidiagonal sum as a stochastic process. -/
def antidiagProcess {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  antidiag (fun k ↦ X k ω) n

/-- The event that input `n + 1` clears the preceding antidiagonal by at least two. -/
def spikeEvent {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) : Set Ω :=
  {ω | antidiagProcess X n ω + 2 ≤ X (n + 1) ω}

/-- Spike events shifted by one so that event `n + 1` is measurable at filtration time `n + 1`
and its conditional expectation is taken against the past at time `n`. -/
def shiftedSpikeEvent {Ω : Type*} (X : ℕ → Ω → ℕ) : ℕ → Set Ω
  | 0 => ∅
  | n + 1 => spikeEvent X n

/-- The event that the Gilbreath diagonal escapes `{0, 1}` at row `n`. -/
def escapeEvent {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) : Set Ω :=
  {ω | diag (fun k ↦ X k ω) n ∉ ({0, 1} : Set ℕ)}

/-! ### A deterministic obstruction to an over-strong reciprocal route -/

/-- The exponentially growing sequence `0, 1, 3, 7, 15, …`. -/
def geometricNoEscape (n : ℕ) : ℕ := 2 ^ n - 1

/-- After the top row, every row of `geometricNoEscape` is again the powers of two. -/
theorem row_geometricNoEscape_succ (i j : ℕ) :
    row geometricNoEscape (i + 1) j = 2 ^ j := by
  induction i generalizing j with
  | zero =>
      rw [row_succ, row_zero, row_zero, geometricNoEscape, geometricNoEscape, pow_succ, Nat.dist]
      have hj : 1 ≤ 2 ^ j := one_le_pow₀ (by omega)
      omega
  | succ i ih =>
      rw [row_succ, ih, ih, pow_succ, Nat.dist]
      have hj : 1 ≤ 2 ^ j := one_le_pow₀ (by omega)
      omega

/-- The geometric obstruction never leaves `{0, 1}` on its diagonal. -/
theorem diag_geometricNoEscape_mem (n : ℕ) :
    diag geometricNoEscape n ∈ ({0, 1} : Set ℕ) := by
  cases n with
  | zero => simp [diag, geometricNoEscape]
  | succ n => simp [diag, row_geometricNoEscape_succ]

/-- A reversed finite geometric sum, used to compute the exact antidiagonal below. -/
theorem sum_pow_two_reverse (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 ^ (n - 1 - i) = 2 ^ n - 1 := by
  calc
    ∑ i ∈ Finset.range n, 2 ^ (n - 1 - i) = ∑ i ∈ Finset.range n, 2 ^ i :=
      Finset.sum_range_reflect (fun i ↦ 2 ^ i) n
    _ = 2 ^ n - 1 := by simpa using Nat.geomSum_eq (m := 2) (by omega) n

/-- The geometric obstruction has exponentially large antidiagonal sums. -/
theorem antidiag_geometricNoEscape (n : ℕ) :
    antidiag geometricNoEscape n = 2 ^ (n + 1) - 2 := by
  rw [antidiag, Finset.sum_range_succ']
  simp only [row_zero, geometricNoEscape, row_geometricNoEscape_succ]
  have hsum : ∑ x ∈ Finset.range n, 2 ^ (n - (x + 1)) =
      ∑ x ∈ Finset.range n, 2 ^ (n - 1 - x) := by
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    omega
  rw [hsum, sum_pow_two_reverse, Nat.sub_zero, pow_succ]
  have hn : 1 ≤ 2 ^ n := one_le_pow₀ (by omega)
  omega

/-- The reciprocal antidiagonal series of `geometricNoEscape` converges geometrically. -/
theorem summable_reciprocal_antidiag_geometricNoEscape :
    Summable (fun n ↦ (1 : ℝ) / (antidiag geometricNoEscape n + 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 summable_geometric_two
  convert hgeom using 1
  funext n
  rw [antidiag_geometricNoEscape]
  have hn : 2 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ n := one_le_pow₀ (by omega)
    omega
  rw [Nat.cast_sub hn]
  norm_num
  simp only [one_div, inv_pow]

/-- **Signpost:** absence of diagonal escapes does not deterministically force reciprocal
antidiagonal divergence.  Any proof of the failure-localized T1 crux must use probabilistic
properties of the i.i.d. heavy-tailed input, not only the pathwise no-escape hypothesis. -/
theorem noEscape_does_not_force_reciprocal_divergence :
    ¬(∀ a : ℕ → ℕ,
      (¬∃ᶠ n in atTop, diag a n ∉ ({0, 1} : Set ℕ)) →
        ¬Summable (fun n ↦ (1 : ℝ) / (antidiag a n + 2))) := by
  intro h
  apply h geometricNoEscape
  · rw [Filter.not_frequently]
    simpa only [not_not] using (Eventually.of_forall diag_geometricNoEscape_mem)
  · exact summable_reciprocal_antidiag_geometricNoEscape

/-! ### Sharpness of one-step anti-tracking at the geometric obstruction -/

/-- If the first `n` entries are `1, 2, 4, …` and the last entry is at most `2 ^ n`, then the
depth-`n` diagonal is already at most one.  Each first-difference step preserves the power-of-two
prefix and halves the allowed range of the last entry. -/
theorem diag_le_one_of_pow_prefix (a : ℕ → ℕ) (n : ℕ)
    (hprefix : ∀ j, j < n → a j = 2 ^ j) (hlast : a n ≤ 2 ^ n) :
    diag a n ≤ 1 := by
  induction n generalizing a with
  | zero => simpa [diag] using hlast
  | succ n ih =>
      have hprefix' : ∀ j, j < n → firstDiff a j = 2 ^ j := by
        intro j hj
        rw [firstDiff, hprefix j (by omega), hprefix (j + 1) (by omega), pow_succ, Nat.dist]
        have hjpow : 1 ≤ 2 ^ j := one_le_pow₀ (by omega)
        omega
      have hlast' : firstDiff a n ≤ 2 ^ n := by
        rw [firstDiff, hprefix n (by omega), Nat.dist]
        rw [pow_succ] at hlast
        have hnpow : 1 ≤ 2 ^ n := one_le_pow₀ (by omega)
        omega
      rw [← diag_firstDiff]
      exact ih (firstDiff a) hprefix' hlast'

/-- Replace the entry immediately after a geometric prefix by an arbitrary value `x`. -/
def geometricNext (n x j : ℕ) : ℕ :=
  if j = n + 1 then x else geometricNoEscape j

/-- The geometric no-escape state saturates the scalar spike threshold: *every* next input at
most `S n + 1` still gives diagonal value zero or one.  Thus the set of one-step admissible
values can be the full interval below the existing spike bound, not a small tracking set. -/
theorem geometricPrefix_allows_every_subthreshold (n x : ℕ)
    (hx : x ≤ antidiag geometricNoEscape n + 1) :
    diag (geometricNext n x) (n + 1) ∈ ({0, 1} : Set ℕ) := by
  have hx' : x ≤ 2 ^ (n + 1) - 1 := by
    rw [antidiag_geometricNoEscape] at hx
    have hn : 2 ≤ 2 ^ (n + 1) := by
      rw [pow_succ]
      have : 1 ≤ 2 ^ n := one_le_pow₀ (by omega)
      omega
    omega
  let b : ℕ → ℕ := firstDiff (geometricNext n x)
  have hbprefix : ∀ j, j < n → b j = 2 ^ j := by
    intro j hj
    change firstDiff (geometricNext n x) j = 2 ^ j
    have hj0 : j ≠ n + 1 := by omega
    have hj1 : j + 1 ≠ n + 1 := by omega
    have hjn : j ≠ n := by omega
    simpa [firstDiff, geometricNext, hj0, hj1, hjn, row_succ] using
      row_geometricNoEscape_succ 0 j
  have hblast : b n ≤ 2 ^ n := by
    change firstDiff (geometricNext n x) n ≤ 2 ^ n
    have hn0 : n ≠ n + 1 := by omega
    simp only [firstDiff, geometricNext, hn0, ↓reduceIte]
    rw [geometricNoEscape, Nat.dist]
    rw [pow_succ] at hx'
    have hn : 1 ≤ 2 ^ n := one_le_pow₀ (by omega)
    omega
  have hdiag : diag b n ≤ 1 := diag_le_one_of_pow_prefix b n hbprefix hblast
  change diag (firstDiff (geometricNext n x)) n ≤ 1 at hdiag
  rw [diag_firstDiff] at hdiag
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Clearing the preceding antidiagonal by two forces a diagonal escape. -/
theorem spikeEvent_subset_escapeEvent {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) :
    spikeEvent X n ⊆ escapeEvent X (n + 1) := by
  intro ω hω
  have hspike := self_le_diag_add_antidiag (fun k ↦ X k ω) n
  simp only [spikeEvent, Set.mem_ofPred_eq, antidiagProcess] at hω
  simp only [escapeEvent, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Every shifted spike event is contained in the escape event at the same row. -/
theorem shiftedSpikeEvent_subset_escapeEvent {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) :
    shiftedSpikeEvent X n ⊆ escapeEvent X n := by
  cases n with
  | zero => simp [shiftedSpikeEvent]
  | succ n => exact spikeEvent_subset_escapeEvent X n

/-- The antidiagonal process at time `n` is measurable in the natural filtration of the inputs. -/
theorem stronglyMeasurable_antidiagProcess_natural
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    StronglyMeasurable[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n]
      (antidiagProcess X n) := by
  rw [Filtration.natural_eq_comap]
  let past : Ω → ((j : Set.Iic n) → ℕ) := fun ω j ↦ X j ω
  let extend : (((j : Set.Iic n) → ℕ)) → ℕ → ℕ := fun x k ↦
    if hk : k ≤ n then x ⟨k, hk⟩ else 0
  let fromPast : (((j : Set.Iic n) → ℕ)) → ℕ := fun x ↦ antidiag (extend x) n
  have hfromPast : StronglyMeasurable fromPast := StronglyMeasurable.of_discrete
  have hpast : Measurable[MeasurableSpace.comap past inferInstance] past :=
    comap_measurable past
  have hcomp : StronglyMeasurable[MeasurableSpace.comap past inferInstance] (fromPast ∘ past) :=
    (hfromPast.measurable.comp hpast).stronglyMeasurable
  convert hcomp using 1
  funext ω
  apply antidiag_congr
  intro k hk
  simp [past, extend, hk]

/-- A `ℕ`-valued input at a later time is independent of the natural filtration of its past.
This is the discrete specialization of the sigma-algebra argument used by Mathlib's second
Borel–Cantelli lemma; unlike the existing normed-space helper, it applies directly to `ℕ`. -/
theorem indep_comap_natural_nat_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    (hX : ∀ i, StronglyMeasurable (X i)) (hindep : iIndepFun X μ) {i j : ℕ} (hij : i < j) :
    Indep (MeasurableSpace.comap (X j) inferInstance) (Filtration.natural X hX i) μ := by
  suffices Indep (⨆ k ∈ ({j} : Set ℕ), MeasurableSpace.comap (X k) inferInstance)
      (⨆ k ∈ {k | k ≤ i}, MeasurableSpace.comap (X k) inferInstance) μ by
    rwa [iSup_singleton] at this
  exact indep_iSup_of_disjoint (fun k ↦ (hX k).measurable.comap_le) hindep (by simpa)

/-- The shifted spike events are adapted to the natural filtration of the inputs. -/
theorem measurableSet_shiftedSpikeEvent_natural
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    MeasurableSet[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n]
      (shiftedSpikeEvent X n) := by
  let hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural X hXs
  change MeasurableSet[ℱ n] (shiftedSpikeEvent X n)
  cases n with
  | zero => simp [shiftedSpikeEvent]
  | succ n =>
      have hS : StronglyMeasurable[ℱ n] (antidiagProcess X n) := by
        simpa [ℱ, hXs] using stronglyMeasurable_antidiagProcess_natural X hX n
      have hS' : StronglyMeasurable[ℱ (n + 1)] (antidiagProcess X n) :=
        hS.mono (ℱ.mono n.le_succ)
      have hX' : StronglyMeasurable[ℱ (n + 1)] (X (n + 1)) := by
        simpa [ℱ, hXs] using Filtration.stronglyAdapted_natural hXs (n + 1)
      simpa only [shiftedSpikeEvent, spikeEvent, Pi.add_apply] using
        (hS'.add stronglyMeasurable_const).measurableSet_le hX'

/-- The conditional probability of a spike event is bounded below by the tail estimate evaluated
at the random, past-measurable antidiagonal threshold.  The proof partitions according to the
value of that threshold; on each fiber, independence turns the conditional expectation into the
corresponding unconditional tail probability. -/
theorem condExp_spikeEvent_lowerBound_on_fiber
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (n k : ℕ) :
    ∀ᵐ ω ∂μ, antidiagProcess X n ω = k →
      c / (antidiagProcess X n ω + 2) ≤
      μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] ω := by
  let hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural X hXs
  have hS : StronglyMeasurable[ℱ n] (antidiagProcess X n) := by
    simpa [ℱ, hXs] using stronglyMeasurable_antidiagProcess_natural X hX n
  have hspikeMeas : MeasurableSet (spikeEvent X n) := by
    have hS' : Measurable (antidiagProcess X n) := (hS.mono (ℱ.le n)).measurable
    simpa only [spikeEvent, Pi.add_apply] using
      measurableSet_le (hS'.add measurable_const) (hX (n + 1))
  rw [show Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) = ℱ by rfl]
  let A : Set Ω := {ω | antidiagProcess X n ω = k}
  let B : Set Ω := {ω | k + 2 ≤ X (n + 1) ω}
  have hAℱ : MeasurableSet[ℱ n] A := by
    exact hS.measurable (measurableSet_singleton k)
  have hA : MeasurableSet A := ℱ.le n A hAℱ
  have hB : MeasurableSet B := measurableSet_le measurable_const (hX (n + 1))
  have hBcomap : MeasurableSet[MeasurableSpace.comap (X (n + 1)) inferInstance] B := by
    exact measurableSet_le measurable_const (comap_measurable (X (n + 1)))
  have hABsubset : A ∩ B ⊆ spikeEvent X n := by
    rintro ω ⟨hAk, hBk⟩
    simp only [A, Set.mem_ofPred_eq] at hAk
    simp only [B, Set.mem_ofPred_eq] at hBk
    simp only [spikeEvent, Set.mem_ofPred_eq]
    omega
  have hmul :
      (A.indicator (fun _ ↦ (1 : ℝ))) * B.indicator (fun _ ↦ (1 : ℝ)) =
        (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
  have hIntB : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hB
  have hIntMul : Integrable
      ((A.indicator (fun _ ↦ (1 : ℝ))) * B.indicator (fun _ ↦ (1 : ℝ))) μ := by
    rw [hmul]
    exact (integrable_const 1).indicator (hA.inter hB)
  have hIntSpike : Integrable ((spikeEvent X n).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hspikeMeas
  have hle :
      (A.indicator (fun _ ↦ (1 : ℝ))) * B.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
        (spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) := by
    rw [hmul]
    exact Eventually.of_forall <|
      Set.indicator_le_indicator_of_subset hABsubset
        (fun _ ↦ zero_le_one : 0 ≤ fun _ : Ω ↦ (1 : ℝ))
  have hmono := condExp_mono (m := ℱ n) hIntMul hIntSpike hle
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_one.indicator hAℱ) hIntMul hIntB
  have hcondB :
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ] fun _ ↦ μ.real B := by
    have hIndep : Indep (MeasurableSpace.comap (X (n + 1)) inferInstance) (ℱ n) μ := by
      simpa [ℱ, hXs] using
        indep_comap_natural_nat_of_lt
          (fun i ↦ (hX i).stronglyMeasurable) hindep n.lt_succ_self
    refine (condExp_indep_eq (hX (n + 1)).comap_le (ℱ.le n)
      (stronglyMeasurable_one.indicator hBcomap) hIndep).trans ?_
    have hintegral : μ[B.indicator (fun _ ↦ (1 : ℝ))] = μ.real B := by
      rw [integral_indicator_const 1 hB, smul_eq_mul, mul_one]
    simpa [hintegral]
  have htailB : c / (k + 2) ≤ μ.real B := by
    have hmeasure : μ B = μ {ω | k + 2 ≤ X 0 ω} := by
      change μ (X (n + 1) ⁻¹' Set.Ici (k + 2)) = μ (X 0 ⁻¹' Set.Ici (k + 2))
      exact (hident (n + 1)).measure_preimage_eq measurableSet_Ici
    have ht := htail (k + 2) (by omega)
    calc
      c / (k + 2) ≤ μ.real {ω | k + 2 ≤ X 0 ω} := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using ht
      _ = μ.real B := by
        simpa only [Measure.real] using (congrArg ENNReal.toReal hmeasure).symm
  filter_upwards [hmono, hpull, hcondB] with ω hmonoω hpullω hcondBω hAk
  calc
    c / (antidiagProcess X n ω + 2) = c / (k + 2) := by rw [hAk]
    _ ≤ μ.real B := htailB
    _ = A.indicator (fun _ ↦ (1 : ℝ)) ω * μ.real B := by simp [A, hAk]
    _ = A.indicator (fun _ ↦ (1 : ℝ)) ω *
        μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω := by rw [hcondBω]
    _ = μ[(A.indicator (fun _ ↦ (1 : ℝ))) * B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω :=
      hpullω.symm
    _ ≤ μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω := hmonoω

/-- The conditional probability of a spike event is bounded below by the tail estimate evaluated
at its random antidiagonal threshold. -/
theorem condExp_spikeEvent_lowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (n : ℕ) :
    ∀ᵐ ω ∂μ, c / (antidiagProcess X n ω + 2) ≤
      μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ k, antidiagProcess X n ω = k →
      c / (antidiagProcess X n ω + 2) ≤
        μ[(spikeEvent X n).indicator (fun _ ↦ (1 : ℝ)) |
          Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] ω :=
    ae_all_iff.2 fun k ↦
      condExp_spikeEvent_lowerBound_on_fiber μ X hX hindep hident c htail n k
  filter_upwards [hall] with ω hω
  exact hω (antidiagProcess X n ω) rfl

/-- **Failure-localized probabilistic reduction for T1.**  It is enough for the reciprocal
antidiagonal series to diverge on paths where the diagonal does *not* already escape infinitely
often.  This localization avoids demanding reciprocal mass on wake-heavy paths where T1 has
already succeeded. -/
theorem heavyTail_diag_escapes_of_not_summable_antidiag_on_noEscape
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (hrecip : ∀ᵐ ω ∂μ,
      (¬∃ᶠ i in atTop, diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ)) →
        ¬Summable (fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2))) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop,
      diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  let hXs : ∀ i, StronglyMeasurable (X i) := fun i ↦ (hX i).stronglyMeasurable
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural X hXs
  let s : ℕ → Set Ω := shiftedSpikeEvent X
  have hs : ∀ n, MeasurableSet[ℱ n] (s n) := by
    intro n
    simpa [ℱ, hXs, s] using measurableSet_shiftedSpikeEvent_natural X hX n
  have hlevy : ∀ᵐ ω ∂μ, ω ∈ limsup s atTop ↔
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        (μ[(s (k + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ k]) ω) atTop atTop :=
    ae_mem_limsup_atTop_iff μ hs
  have hcond : ∀ᵐ ω ∂μ, ∀ n,
      c / (antidiagProcess X n ω + 2) ≤
        μ[(s (n + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω :=
    ae_all_iff.2 fun n ↦ by
      simpa [s, shiftedSpikeEvent, ℱ, hXs] using
        condExp_spikeEvent_lowerBound μ X hX hindep hident c htail n
  have hpredictable : ∀ᵐ ω ∂μ,
      ¬Summable (fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2)) →
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          (μ[(s (k + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ k]) ω) atTop atTop := by
    filter_upwards [hcond] with ω hcondω
    intro hrecipω
    let q : ℕ → ℝ := fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2)
    have hq_nonneg : ∀ n, 0 ≤ q n := fun n ↦ by
      simp only [q]
      positivity
    have hq : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, q k) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hq_nonneg).1 (by
        simpa [q] using hrecipω)
    have hcq : Tendsto (fun N ↦ c * ∑ k ∈ Finset.range N, q k) atTop atTop :=
      Tendsto.const_mul_atTop hc hq
    apply tendsto_atTop_mono (fun N ↦ ?_) hcq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simpa only [q, div_eq_mul_inv, one_mul] using hcondω k
  filter_upwards [hlevy, hpredictable, hrecip] with ω hlevyω hpredictableω hrecipω
  by_contra hnoEscape
  have hlimsupω : ω ∈ limsup s atTop :=
    hlevyω.2 (hpredictableω (hrecipω hnoEscape))
  have hfreq : ∃ᶠ n in atTop, ω ∈ s n :=
    mem_limsup_iff_frequently_mem.1 hlimsupω
  have hfreqEscape : ∃ᶠ n in atTop, ω ∈ escapeEvent X n :=
    hfreq.mono fun n hn ↦ shiftedSpikeEvent_subset_escapeEvent X n hn
  exact hnoEscape (by simpa only [escapeEvent, Set.mem_ofPred_eq] using hfreqEscape)

/-- A convenient stronger-input corollary of
`heavyTail_diag_escapes_of_not_summable_antidiag_on_noEscape`: almost-sure reciprocal divergence
also forces infinitely many diagonal escapes. -/
theorem heavyTail_diag_escapes_of_not_summable_antidiag
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (hrecip : ∀ᵐ ω ∂μ,
      ¬Summable (fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2))) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop,
      diag (fun n ↦ X n ω) i ∉ ({0, 1} : Set ℕ) := by
  apply heavyTail_diag_escapes_of_not_summable_antidiag_on_noEscape
    μ X hX hindep hident c hc htail
  filter_upwards [hrecip] with ω hrecipω
  exact fun _ ↦ hrecipω

end

end LeanFormalizations.Gilbreath
