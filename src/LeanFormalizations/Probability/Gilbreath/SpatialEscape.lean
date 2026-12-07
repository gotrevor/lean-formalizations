/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.ParityEscape
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Spatial transport of eventual binary behavior

A bounded forcing column with infinitely many nonzero entries absorbs every
finite initial value in the column to its left. For a nontrivial i.i.d. law,
nonzero entries recur in every column. Stationarity then makes eventual binary
behavior agree almost surely in all columns, and Kolmogorov's zero-one law
applies to its spatial tail representative.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Once bounded forcing has absorbed a state, the state stays bounded. -/
theorem dist_recurrence_le_after (u v : ℕ → ℕ) (M N : ℕ)
    (hrec : ∀ n, u (n + 1) = Nat.dist (u n) (v n))
    (hv : ∀ n, N ≤ n → v n ≤ M) (hu : u N ≤ M) :
    ∀ n, N ≤ n → u n ≤ M := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hu
  | succ n hn ih =>
      rw [hrec, Nat.dist]
      have := hv n hn
      omega

/-- Infinitely many positive bounded inputs absorb every natural initial state
under absolute-difference iteration. No frequency rate is required. -/
theorem eventually_le_of_dist_recurrence (u v : ℕ → ℕ) (M : ℕ)
    (hrec : ∀ n, u (n + 1) = Nat.dist (u n) (v n))
    (hv : ∀ᶠ n in atTop, v n ≤ M)
    (hpos : ∃ᶠ n in atTop, v n ≠ 0) :
    ∀ᶠ n in atTop, u n ≤ M := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 hv
  have hex : ∃ x, ∃ n, N ≤ n ∧ u n = x := ⟨u N, N, le_rfl, rfl⟩
  obtain ⟨n, hn, hmin⟩ := Nat.find_spec hex
  have hbound : u n ≤ M := by
    by_contra hlarge
    have hlower : ∀ k, N ≤ k → u n ≤ u k := by
      intro k hk
      rw [hmin]
      exact Nat.find_min' hex ⟨k, hk, rfl⟩
    have hdown : ∀ k, n ≤ k → u k ≤ u n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
          rw [hrec, Nat.dist]
          have := hN k (by omega)
          omega
    obtain ⟨k, hk, hp⟩ := frequently_atTop.1 hpos n
    have h₁ := hlower (k + 1) (by omega)
    have h₂ := hdown k hk
    have h₃ := hN k (by omega)
    rw [hrec, Nat.dist] at h₁
    omega
  exact eventually_atTop.2 ⟨n,
    dist_recurrence_le_after u v M n hrec (fun k hk ↦ hN k (by omega)) hbound⟩

/-- A bounded column with recurring nonzero entries absorbs its left neighbor. -/
theorem eventually_row_le_of_right (a : ℕ → ℕ) (j M : ℕ)
    (hbound : ∀ᶠ n in atTop, row a n (j + 1) ≤ M)
    (hpos : ∃ᶠ n in atTop, row a n (j + 1) ≠ 0) :
    ∀ᶠ n in atTop, row a n j ≤ M :=
  eventually_le_of_dist_recurrence (fun n ↦ row a n j)
    (fun n ↦ row a n (j + 1)) M (fun _ ↦ rfl) hbound hpos

/-- A spike at the very first input persists forever in the left column. -/
theorem row_singleSpike_at_zero (A n j : ℕ) :
    row (singleSpike 0 A) n j = singleSpike 0 A j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      rw [row_succ, ih, ih]
      simp [singleSpike, Nat.dist_zero_right]

/-- **Negative control for tail invariance.** Changing only the first input
can change eventual binary behavior on deterministic sequences. The spatial
zero-one theorem needs the almost-sure nonzero recurrence of the i.i.d. law;
one cannot simply declare the diagonal event to be a pointwise tail event. -/
theorem not_deterministic_finiteChange_invariance :
    ¬ (∀ a b : ℕ → ℕ, (∀ᶠ n in atTop, a n = b n) →
      ((∀ᶠ n in atTop, diag a n ≤ 1) ↔ (∀ᶠ n in atTop, diag b n ≤ 1))) := by
  intro h
  have he : ∀ᶠ n in atTop, singleSpike 0 2 n = (0 : ℕ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [singleSpike, show n ≠ 0 by omega]
  have hz : ∀ᶠ n in atTop, diag (fun _ : ℕ ↦ 0) n ≤ 1 := by
    simp [diag]
  obtain ⟨n, hn⟩ := ((h (singleSpike 0 2) (fun _ ↦ 0) he).2 hz).exists
  simpa [diag, row_singleSpike_at_zero, singleSpike] using hn

/-- Each finite entry is a measurable functional of the whole input sequence. -/
theorem measurable_row (n j : ℕ) : Measurable (fun a : ℕ → ℕ ↦ row a n j) := by
  induction n generalizing j with
  | zero => exact measurable_pi_apply j
  | succ n ih =>
      convert ((ih j).sub (ih (j + 1))).add ((ih (j + 1)).sub (ih j)) using 1
      funext a
      rfl

/-- The event that a specified spatial column eventually becomes binary. -/
def binaryColumnEvent {Ω : Type*} (X : ℕ → Ω → ℕ) (j : ℕ) : Set Ω :=
  {ω | ∀ᶠ n in atTop, row (fun i ↦ X i ω) n j ≤ 1}

theorem measurableSet_binaryColumnEvent {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (j : ℕ) :
    MeasurableSet (binaryColumnEvent X j) := by
  have he : binaryColumnEvent X j =
      ⋃ N : ℕ, ⋂ n ≥ N, {ω | row (fun i ↦ X i ω) n j ≤ 1} := by
    ext ω
    simp [binaryColumnEvent, eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦
      measurableSet_le ((measurable_row n j).comp (Measurable.of_eval hX))
        measurable_const

noncomputable section

/-- Every spatial shift has the same full sequence law. -/
theorem identDistrib_shift_sequence
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) (j : ℕ) :
    IdentDistrib (fun ω i ↦ X (j + i) ω) (fun ω i ↦ X i ω) μ μ := by
  exact IdentDistrib.pi (fun i ↦ (hident (j + i)).trans (hident i).symm)
    (hindep.precomp (fun _ _ h ↦ Nat.add_left_cancel h)) hindep

/-- The probability of eventual binary behavior is independent of the column. -/
theorem measure_binaryColumnEvent_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) (j : ℕ) :
    μ (binaryColumnEvent X j) = μ (binaryColumnEvent X 0) := by
  have h := (identDistrib_shift_sequence μ X hindep hident j).measure_mem_eq
    (measurableSet_binaryColumnEvent (fun n (a : ℕ → ℕ) ↦ a n)
      (fun n ↦ measurable_pi_apply n) 0)
  have he (ω : Ω) (n : ℕ) : row (fun i ↦ X (j + i) ω) n 0 =
      row (fun i ↦ X i ω) n j := by
    simpa only [Nat.add_zero] using row_shift_input (fun i ↦ X i ω) j n 0
  simpa only [Set.preimage_ofPred_eq, binaryColumnEvent, he] using h

/-- Recurring nonzero entries hold simultaneously in every column for any
nontrivial i.i.d. natural-valued law. -/
theorem ae_all_columns_frequently_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s}) :
    ∀ᵐ ω ∂μ, ∀ j, ∃ᶠ n in atTop, row (fun i ↦ X i ω) n j ≠ 0 := by
  apply ae_all_iff.2
  intro j
  have hjr : 0 < μ.real {ω | X j ω = r} := by
    simpa only [measureReal_def] using
      (hident j).measure_mem_eq (MeasurableSet.singleton r) ▸ hr
  have hjs : 0 < μ.real {ω | X j ω = s} := by
    simpa only [measureReal_def] using
      (hident j).measure_mem_eq (MeasurableSet.singleton s) ▸ hs
  have h := ae_frequently_diag_ne_zero_of_two_atoms μ (fun i ↦ X (j + i))
    (fun i ↦ hX (j + i)) (hindep.precomp (fun _ _ h ↦ Nat.add_left_cancel h))
    (fun i ↦ (hident (j + i)).trans (hident (j + 0)).symm) r s hrs
    (by simpa using hjr) (by simpa using hjs)
  have he (ω : Ω) (n : ℕ) : row (fun i ↦ X (j + i) ω) n 0 =
      row (fun i ↦ X i ω) n j := by
    simpa only [Nat.add_zero] using row_shift_input (fun i ↦ X i ω) j n 0
  simpa only [diag, he] using h

/-- Under a nontrivial i.i.d. law, eventual binary behavior agrees almost
surely in every spatial column. The nonzero recurrence hypothesis is essential
to the deterministic absorption argument. -/
theorem ae_binaryColumnEvent_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s}) :
    ∀ᵐ ω ∂μ, ∀ j, (ω ∈ binaryColumnEvent X j ↔ ω ∈ binaryColumnEvent X 0) := by
  have hpos := ae_all_columns_frequently_ne_zero μ X hX hindep hident r s hrs hr hs
  have hstep : ∀ j, binaryColumnEvent X (j + 1) =ᵐ[μ] binaryColumnEvent X j := by
    intro j
    apply ae_eq_of_ae_subset_of_measure_ge
    · filter_upwards [hpos] with ω hω
      exact fun hb ↦ eventually_row_le_of_right (fun i ↦ X i ω) j 1 hb (hω (j + 1))
    · rw [measure_binaryColumnEvent_eq μ X hX hindep hident (j + 1),
        measure_binaryColumnEvent_eq μ X hX hindep hident j]
    · exact (measurableSet_binaryColumnEvent X hX (j + 1)).nullMeasurableSet
    · exact measure_ne_top μ _
  have hall : ∀ j, binaryColumnEvent X j =ᵐ[μ] binaryColumnEvent X 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep j).trans ih
  exact ae_all_iff.2 fun j ↦ (hall j).mono fun _ h ↦ h

/-- The event that arbitrarily distant columns eventually become binary is
measurable in the input tail sigma algebra. This is a purely structural fact,
independent of the probability law. -/
theorem measurableSet_spatialBinary_limsup_tail
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ) :
    MeasurableSet[limsup (fun i ↦ MeasurableSpace.comap (X i) inferInstance) atTop]
      (limsup (binaryColumnEvent X) atTop) := by
  rw [limsup_eq_iInf_iSup_of_nat', MeasurableSpace.measurableSet_iInf]
  intro N
  let m : MeasurableSpace Ω := ⨆ i : ℕ, MeasurableSpace.comap (X (i + N)) inferInstance
  change MeasurableSet[m] (limsup (binaryColumnEvent X) atTop)
  rw [← limsup_nat_add (binaryColumnEvent X) N]
  apply @MeasurableSet.measurableSet_limsup Ω m
  intro j
  let Y : ℕ → Ω → ℕ := fun i ↦ X (j + N + i)
  have hY : ∀ i, @Measurable Ω ℕ m inferInstance (Y i) := by
    intro i
    rw [measurable_iff_comap_le]
    exact le_iSup_of_le (j + i) (by simp [Y, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  have he : binaryColumnEvent X (j + N) = binaryColumnEvent Y 0 := by
    ext ω
    have he (n : ℕ) : row (fun i ↦ Y i ω) n 0 =
        row (fun i ↦ X i ω) n (j + N) := by
      simpa only [Nat.add_zero] using row_shift_input (fun i ↦ X i ω) (j + N) n 0
    simp only [binaryColumnEvent, Set.mem_ofPred_eq, he]
  rw [he]
  exact @measurableSet_binaryColumnEvent Ω m Y hY 0

/-- **Spatial zero-one law.** For every nontrivial i.i.d. natural-valued
law, eventual binary behavior of the Gilbreath diagonal has probability zero
or one. No tail bound, moment assumption, or support-gap assumption is used. -/
theorem measure_binaryColumnEvent_zero_or_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s}) :
    μ (binaryColumnEvent X 0) = 0 ∨ μ (binaryColumnEvent X 0) = 1 := by
  have he : limsup (binaryColumnEvent X) atTop =ᵐ[μ] binaryColumnEvent X 0 := by
    filter_upwards [ae_binaryColumnEvent_eq_zero μ X hX hindep hident r s hrs hr hs]
      with ω hω
    simp only [mem_limsup_iff_frequently_mem]
    simp only [hω, frequently_const]
  rw [← measure_congr he]
  exact measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun i ↦ (hX i).comap_le) hindep
    (measurableSet_spatialBinary_limsup_tail X)

/-- The complement of eventual binary behavior is exactly infinite escape. -/
theorem not_mem_binaryColumnEvent_zero_iff {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) :
    ω ∉ binaryColumnEvent X 0 ↔
      ∃ᶠ n in atTop, diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ) := by
  change (¬∀ᶠ n in atTop, row (fun i ↦ X i ω) n 0 ≤ 1) ↔ _
  rw [not_eventually]
  apply frequently_congr
  exact Eventually.of_forall fun n ↦ by
    simp only [diag, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- A new spatial constraint on failure paths: almost surely, if the left
diagonal has only finitely many escapes, then every fixed spatial column
eventually becomes binary. The stabilization time may depend on the column;
no uniform moving-front or antidiagonal estimate is asserted. -/
theorem ae_noEscape_all_columns_eventually_binary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s}) :
    ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ)) →
      ∀ j, ∀ᶠ n in atTop, row (fun i ↦ X i ω) n j ≤ 1 := by
  filter_upwards [ae_binaryColumnEvent_eq_zero μ X hX hindep hident r s hrs hr hs]
    with ω hω
  intro hno
  have hzero : ω ∈ binaryColumnEvent X 0 := by
    by_contra hn
    exact hno ((not_mem_binaryColumnEvent_zero_iff X ω).1 hn)
  exact fun j ↦ (hω j).2 hzero

/-- **Positive-probability upgrade.** For a nontrivial i.i.d. law, proving
infinite diagonal escape on any event of positive probability already proves
almost-sure infinite escape. This does not manufacture the positive probability. -/
theorem ae_diag_escapes_of_pos_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s})
    (hpos : 0 < μ {ω | ∃ᶠ n in atTop,
      diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ)}) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
      diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ) := by
  have he : {ω | ∃ᶠ n in atTop,
      diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ)} = (binaryColumnEvent X 0)ᶜ := by
    ext ω
    exact (not_mem_binaryColumnEvent_zero_iff X ω).symm
  rcases measure_binaryColumnEvent_zero_or_one μ X hX hindep hident r s hrs hr hs
    with hz | ho
  · rw [ae_iff]
    simpa only [← Set.compl_ofPred, he, compl_compl] using hz
  · rw [he, (prob_compl_eq_zero_iff (measurableSet_binaryColumnEvent X hX 0)).2 ho]
      at hpos
    exact (lt_irrefl _ hpos).elim

/-- If the diagonal is eventually binary almost surely, its marginal escape
probabilities tend to zero. This implication uses no independence. -/
theorem tendsto_escapeProbability_zero_of_ae_binary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0) :
    Tendsto (fun n ↦ μ.real (escapeEvent X n)) atTop (nhds 0) := by
  have hm : ∀ n, MeasurableSet (escapeEvent X n) := by
    intro n
    exact ((measurable_row n 0).comp (Measurable.of_eval hX))
      (MeasurableSet.of_discrete : MeasurableSet (({0, 1} : Set ℕ)ᶜ))
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := μ) (A := ∅) MeasurableSet.empty hm (by
      filter_upwards [hbin] with ω hω
      filter_upwards [hω] with n hn
      simp only [escapeEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_not, diag]
      omega)
  have ht' : Tendsto (fun n ↦ μ (escapeEvent X n)) atTop (nhds 0) := by simpa using ht
  simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht'

/-- **Unconditional marginal criterion.** For a nontrivial i.i.d. law, it
suffices to rule out convergence of the one-time escape probabilities to zero.
Unlike a failure-localized reciprocal wrapper, the premise concerns finite
triangles under the original law and is a stronger sufficient target, not a
claimed equivalence. No such lower bound is asserted here for general heavy tails. -/
theorem ae_diag_escapes_of_not_tendsto_escapeProbability_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s})
    (hmarginal : ¬Tendsto (fun n ↦ μ.real (escapeEvent X n)) atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
      diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ) := by
  rcases measure_binaryColumnEvent_zero_or_one μ X hX hindep hident r s hrs hr hs
    with hz | ho
  · have hnot : ∀ᵐ ω ∂μ, ω ∉ binaryColumnEvent X 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    exact hnot.mono fun ω hω ↦ (not_mem_binaryColumnEvent_zero_iff X ω).1 hω
  · have hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0 :=
      (mem_ae_iff_prob_eq_one (measurableSet_binaryColumnEvent X hX 0)).2 ho
    exact (hmarginal (tendsto_escapeProbability_zero_of_ae_binary μ X hX hbin)).elim

/-- A quantitative finite-triangle target for the remaining heavy-tail case.
Open as a consequence of T1's assumptions: at arbitrarily late
deterministic times, the escape probability stays above a fixed positive number
which may depend on the law. Finite computations through time 1024 distinguish the
Pareto/dyadic samples from bounded controls, but dilute and gapped laws are noisy.
No asymptotic estimate or uniform constant follows from those samples. -/
def PersistentMarginalEscape {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ μ.real (escapeEvent X n)

/-- The persistent-marginal estimate, if established, closes T1 using only the
tail's already-proved supply of two distinct atoms. -/
theorem heavyTail_diag_escapes_of_persistentMarginalEscape
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (hmarginal : PersistentMarginalEscape μ X) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
      diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ) := by
  obtain ⟨r, s, hrs, hr, hs⟩ := heavyTail_has_two_atoms μ (X 0) c hc htail
  apply ae_diag_escapes_of_not_tendsto_escapeProbability_zero μ X hX hindep hident
    r s (Nat.ne_of_lt hrs) hr hs
  intro ht
  obtain ⟨ε, hε, hf⟩ := hmarginal
  have hsmall : ∀ᶠ n in atTop, μ.real (escapeEvent X n) < ε :=
    ht (Iio_mem_nhds hε)
  obtain ⟨n, hn, hn'⟩ := (hf.and_eventually hsmall).exists
  exact (not_lt_of_ge hn) hn'

/-- An escape somewhere in the deterministic interval `[n, 2*n]`. -/
def blockEscapeEvent {Ω : Type*} (X : ℕ → Ω → ℕ) (n : ℕ) : Set Ω :=
  {ω | ∃ k, n ≤ k ∧ k ≤ 2 * n ∧ ω ∈ escapeEvent X k}

theorem measurableSet_blockEscapeEvent {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    MeasurableSet (blockEscapeEvent X n) := by
  have he : blockEscapeEvent X n =
      ⋃ k : ℕ, ⋃ (_ : n ≤ k), ⋃ (_ : k ≤ 2 * n), escapeEvent X k := by
    ext ω
    simp [blockEscapeEvent, and_left_comm]
  rw [he]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦
      ((measurable_row k 0).comp (Measurable.of_eval hX))
        (MeasurableSet.of_discrete : MeasurableSet (({0, 1} : Set ℕ)ᶜ))

/-- Almost-sure eventual binary behavior forces the probability of an escape
anywhere in `[n,2*n]` to vanish, even though the window length grows. -/
theorem tendsto_blockEscapeProbability_zero_of_ae_binary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0) :
    Tendsto (fun n ↦ μ.real (blockEscapeEvent X n)) atTop (nhds 0) := by
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := μ) (A := ∅) MeasurableSet.empty (measurableSet_blockEscapeEvent X hX) (by
      filter_upwards [hbin] with ω hω
      obtain ⟨N, hN⟩ := eventually_atTop.1 hω
      apply eventually_atTop.2
      refine ⟨N, fun n hn ↦ ?_⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hnk, _, hk⟩
      have hb := hN k (le_trans hn hnk)
      change diag (fun i ↦ X i ω) k ∉ ({0, 1} : Set ℕ) at hk
      simp only [diag, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      omega)
  have ht' : Tendsto (fun n ↦ μ (blockEscapeEvent X n)) atTop (nhds 0) := by
    simpa using ht
  simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht'

/-- The weaker finite-window target: a law-dependent positive probability of
at least one escape in `[n,2*n]` at arbitrarily late deterministic scales.
Open under T1's hypotheses. This permits marginal escape probabilities
to tend to zero. Finite half-window computations motivate it but prove no
asymptotic estimate; neither necessity nor equivalence to T1 is claimed. -/
def PersistentBlockEscape {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ μ.real (blockEscapeEvent X n)

/-- A persistent single-time escape probability implies the window estimate. -/
theorem PersistentMarginalEscape.block
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (h : PersistentMarginalEscape μ X) :
    PersistentBlockEscape μ X := by
  obtain ⟨ε, hε, hf⟩ := h
  refine ⟨ε, hε, hf.mono fun n hn ↦ hn.trans ?_⟩
  exact measureReal_mono (fun _ hω ↦ ⟨n, le_rfl, by omega, hω⟩) (measure_ne_top μ _)

/-- **Finite-window route to T1.** A fixed positive lower bound on the
unconditional probability of some escape in `[n,2*n]`, at arbitrarily late
scales, suffices. Windows need not be independent or disjoint. The spatial
zero-one law is the step which upgrades this estimate to almost-sure escape. -/
theorem heavyTail_diag_escapes_of_persistentBlockEscape
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (hblock : PersistentBlockEscape μ X) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
      diag (fun i ↦ X i ω) n ∉ ({0, 1} : Set ℕ) := by
  obtain ⟨r, s, hrs, hr, hs⟩ := heavyTail_has_two_atoms μ (X 0) c hc htail
  rcases measure_binaryColumnEvent_zero_or_one μ X hX hindep hident r s
    (Nat.ne_of_lt hrs) hr hs with hz | ho
  · have hnot : ∀ᵐ ω ∂μ, ω ∉ binaryColumnEvent X 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    exact hnot.mono fun ω hω ↦ (not_mem_binaryColumnEvent_zero_iff X ω).1 hω
  · have hbin : ∀ᵐ ω ∂μ, ω ∈ binaryColumnEvent X 0 :=
      (mem_ae_iff_prob_eq_one (measurableSet_binaryColumnEvent X hX 0)).2 ho
    obtain ⟨ε, hε, hf⟩ := hblock
    have hsmall : ∀ᶠ n in atTop, μ.real (blockEscapeEvent X n) < ε :=
      (tendsto_blockEscapeProbability_zero_of_ae_binary μ X hX hbin) (Iio_mem_nhds hε)
    obtain ⟨n, hn, hn'⟩ := (hf.and_eventually hsmall).exists
    exact ((not_lt_of_ge hn) hn').elim

end
end LeanFormalizations.Gilbreath
