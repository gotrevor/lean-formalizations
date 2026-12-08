/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.BlockDynamics

/-!
# Fixed-atom trials on predictable opportunities

An input value with positive mass hits infinitely many past-measurable opportunities almost
surely. Iterating this fact rules out recurrent counterfactual escapes from a fixed finite
run of that value on paths whose actual diagonal escapes only finitely often.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- Exact conditional probability of a predictable opportunity followed by a specified atom. -/
theorem condExp_predictable_inter_atom
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (n r : ℕ) (A : Set Ω)
    (hA : MeasurableSet[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] A) :
    μ[(A ∩ {ω | X (n + 1) ω = r}).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n] =ᵐ[μ]
      fun ω ↦ μ.real {ω | X 0 ω = r} * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  let B : Set Ω := {ω | X (n + 1) ω = r}
  have hA' : MeasurableSet A := (ℱ.le n) _ hA
  have hB : MeasurableSet B := (hX (n + 1)) (measurableSet_singleton r)
  have hBc : MeasurableSet[MeasurableSpace.comap (X (n + 1)) inferInstance] B :=
    (comap_measurable (X (n + 1))) (measurableSet_singleton r)
  have hmul : (A.indicator (fun _ ↦ (1 : ℝ))) * B.indicator (fun _ ↦ (1 : ℝ)) =
      (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  have hIntB : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hB
  have hIntMul : Integrable
      ((A.indicator (fun _ ↦ (1 : ℝ))) * B.indicator (fun _ ↦ (1 : ℝ))) μ := by
    rw [hmul]
    exact (integrable_const 1).indicator (hA'.inter hB)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_one.indicator hA) hIntMul hIntB
  have hcond : μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun _ ↦ μ.real {ω | X 0 ω = r} := by
    have hi : Indep (MeasurableSpace.comap (X (n + 1)) inferInstance) (ℱ n) μ :=
      indep_comap_natural_nat_of_lt (fun i ↦ (hX i).stronglyMeasurable) hindep n.lt_succ_self
    refine (condExp_indep_eq (hX (n + 1)).comap_le (ℱ.le n)
      (stronglyMeasurable_one.indicator hBc) hi).trans ?_
    have hm : μ B = μ {ω | X 0 ω = r} :=
      (hident (n + 1)).measure_preimage_eq (measurableSet_singleton r)
    have hint : μ[B.indicator (fun _ ↦ (1 : ℝ))] = μ.real {ω | X 0 ω = r} := by
      rw [integral_indicator_const 1 hB, smul_eq_mul, mul_one, Measure.real, hm]
      rfl
    exact Eventually.of_forall fun _ ↦ hint
  change μ[(A.indicator (fun _ ↦ (1 : ℝ))) * B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
    (A.indicator (fun _ ↦ (1 : ℝ))) * μ[B.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] at hpull
  rw [hmul] at hpull
  filter_upwards [hpull, hcond] with ω hp hc
  change μ[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω = _
  rw [hp, Pi.mul_apply, hc, mul_comm]

/-- A positive-probability atom hits infinitely many predictable opportunities, regardless of
how sparsely or adaptively those opportunities arise. -/
theorem ae_frequently_predictable_atom
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr : 0 < μ.real {ω | X 0 ω = r}) (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet[Filtration.natural X
      (fun i ↦ (hX i).stronglyMeasurable) n] (A n)) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, ω ∈ A n) →
      ∃ᶠ n in atTop, ω ∈ A n ∧ X (n + 1) ω = r := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  let s : ℕ → Set Ω
    | 0 => ∅
    | n + 1 => A n ∩ {ω | X (n + 1) ω = r}
  have hs : ∀ n, MeasurableSet[ℱ n] (s n) := by
    intro n
    cases n with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ n =>
        apply ((ℱ.mono n.le_succ) _ (hA n)).inter
        exact (Filtration.stronglyAdapted_natural
          (fun i ↦ (hX i).stronglyMeasurable) (n + 1)).measurable (measurableSet_singleton r)
  have hlevy := ae_mem_limsup_atTop_iff μ hs
  have hcond : ∀ᵐ ω ∂μ, ∀ n,
      μ[(s (n + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω =
        μ.real {ω | X 0 ω = r} * (A n).indicator (fun _ ↦ (1 : ℝ)) ω :=
    ae_all_iff.2 fun n ↦ condExp_predictable_inter_atom μ X hX hindep hident n r (A n) (hA n)
  filter_upwards [hlevy, hcond] with ω hl hc
  intro hfreq
  have hdiv : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (A k).indicator (fun _ ↦ (1 : ℝ)) ω) atTop atTop := by
    have hm : ω ∈ limsup A atTop := mem_limsup_iff_frequently_mem.2 hfreq
    rw [Set.limsup_eq_tendsto_sum_indicator_atTop (zero_lt_one (α := ℝ)) A] at hm
    exact hm
  have hdiv' := Tendsto.const_mul_atTop hr hdiv
  have hm : ω ∈ limsup s atTop := hl.2 (by
    convert hdiv' using 1
    funext N
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hc k)
  have hf := mem_limsup_iff_frequently_mem.1 hm
  apply frequently_atTop.2
  intro N
  obtain ⟨m, hmN, hms⟩ := frequently_atTop.1 hf (N + 1)
  cases m with
  | zero => omega
  | succ m => exact ⟨m, by omega, hms⟩

/-- Any natural-valued functional of a finite prefix is measurable in the natural filtration. -/
theorem stronglyMeasurable_prefixFunctional_natural
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) (F : (ℕ → ℕ) → ℕ)
    (hF : ∀ a b, (∀ j, j ≤ n → a j = b j) → F a = F b) :
    StronglyMeasurable[Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable) n]
      (fun ω ↦ F (fun j ↦ X j ω)) := by
  rw [Filtration.natural_eq_comap]
  let past : Ω → ((j : Set.Iic n) → ℕ) := fun ω j ↦ X j ω
  let extend : ((j : Set.Iic n) → ℕ) → ℕ → ℕ := fun x j ↦
    if hj : j ≤ n then x ⟨j, hj⟩ else 0
  have hf : StronglyMeasurable (fun x ↦ F (extend x)) := StronglyMeasurable.of_discrete
  have hp : Measurable[MeasurableSpace.comap past inferInstance] past := comap_measurable past
  have hc := (hf.measurable.comp hp).stronglyMeasurable
  convert hc using 1
  funext ω
  apply hF
  intro j hj
  simp [extend, past, hj]

/-- Replace the unknown future after time `n` by the constant value `r`. -/
def constantContinuation (a : ℕ → ℕ) (n r j : ℕ) : ℕ :=
  if j ≤ n then a j else r

/-- The counterfactual diagonal after appending `k` copies of `r` to the observed prefix. -/
def atomRunOutput (a : ℕ → ℕ) (n r k : ℕ) : ℕ :=
  diag (constantContinuation a n r) (n + k)

theorem atomRunOutput_congr (a b : ℕ → ℕ) (n r k : ℕ)
    (h : ∀ j, j ≤ n → a j = b j) :
    atomRunOutput a n r k = atomRunOutput b n r k := by
  have he : constantContinuation a n r = constantContinuation b n r := by
    funext j
    by_cases hj : j ≤ n <;> simp [constantContinuation, hj, h]
  simp only [atomRunOutput, he]

theorem atomRunOutput_zero (a : ℕ → ℕ) (n r : ℕ) :
    atomRunOutput a n r 0 = diag a n := by
  simp only [atomRunOutput, Nat.add_zero, diag]
  apply row_congr
  intro j hj hj'
  simp [constantContinuation, show j ≤ n by omega]

/-- When the next actual input equals `r`, one counterfactual step becomes an actual step. -/
theorem atomRunOutput_succ_of_eq (a : ℕ → ℕ) (n r k : ℕ) (h : a (n + 1) = r) :
    atomRunOutput a n r (k + 1) = atomRunOutput a (n + 1) r k := by
  have he : constantContinuation a n r = constantContinuation a (n + 1) r := by
    funext j
    by_cases hj : j ≤ n
    · simp [constantContinuation, hj, show j ≤ n + 1 by omega]
    · by_cases hj' : j ≤ n + 1
      · have heq : j = n + 1 := by omega
        simp [constantContinuation, hj, hj', heq, h]
      · simp [constantContinuation, hj, hj']
  simp only [atomRunOutput, he, show n + (k + 1) = n + 1 + k by omega]

/-- Recurring counterfactual escapes from a fixed finite run of a positive-mass atom force
recurring actual escapes. The probability cost can depend on the run length; it never depends
on the past state or on the spacing of the opportunities. -/
theorem ae_frequently_atomRunOutput_imp_escape
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr : 0 < μ.real {ω | X 0 ω = r}) (k : ℕ) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, 2 ≤ atomRunOutput (fun j ↦ X j ω) n r k) →
      ∃ᶠ n in atTop, 2 ≤ diag (fun j ↦ X j ω) n := by
  induction k with
  | zero =>
      exact Eventually.of_forall fun ω h ↦ by simpa only [atomRunOutput_zero] using h
  | succ k ih =>
      let A : ℕ → Set Ω := fun n ↦ {ω | 2 ≤ atomRunOutput (fun j ↦ X j ω) n r (k + 1)}
      have hA : ∀ n, MeasurableSet[Filtration.natural X
          (fun i ↦ (hX i).stronglyMeasurable) n] (A n) := by
        intro n
        have hm := stronglyMeasurable_prefixFunctional_natural X hX n
          (fun a ↦ atomRunOutput a n r (k + 1))
          (fun a b h ↦ atomRunOutput_congr a b n r (k + 1) h)
        exact stronglyMeasurable_const.measurableSet_le hm
      have ht := ae_frequently_predictable_atom μ X hX hindep hident r hr A hA
      filter_upwards [ih, ht] with ω hi htω
      intro hf
      have hhit := htω hf
      apply hi
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, he, hx⟩ := frequently_atTop.1 hhit N
      refine ⟨n + 1, by omega, ?_⟩
      change 2 ≤ atomRunOutput (fun j ↦ X j ω) n r (k + 1) at he
      rwa [atomRunOutput_succ_of_eq _ n r k hx] at he

/-- **A necessary condition on failure paths.** For every fixed run length, appending that
many copies of a positive-mass atom eventually has counterfactual diagonal at most one.
This uses independence essentially and excludes the geometric obstruction when the atom is zero.
The eventual cutoff may depend on the run length: no uniformity in `k` is claimed. -/
theorem ae_noEscape_eventually_atomRun_safe
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr : 0 < μ.real {ω | X 0 ω = r}) :
    ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      ∀ k, ∀ᶠ n in atTop, atomRunOutput (fun j ↦ X j ω) n r k ≤ 1 := by
  have hall := ae_all_iff.2 fun k ↦
    ae_frequently_atomRunOutput_imp_escape μ X hX hindep hident r hr k
  filter_upwards [hall] with ω hω
  intro hno k
  have hfin : ¬∃ᶠ n in atTop, 2 ≤ atomRunOutput (fun j ↦ X j ω) n r k := by
    intro hf
    apply hno
    exact (hω k hf).mono fun n hn ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  filter_upwards [Filter.not_frequently.mp hfin] with n hn
  omega

/-- The general constant-run output at length two agrees with the antidiagonal echo. -/
theorem atomRunOutput_two (a : ℕ → ℕ) (n r : ℕ) :
    atomRunOutput a n r 2 = twoStepOutput (antidiagState a n) n r r := by
  rw [twoStepOutput_eq_diag]
  have he : constantContinuation a n r = appendPair a n r r := by
    funext j
    simp [constantContinuation, appendPair]
  simp [atomRunOutput, he]

/-- Failure paths eventually have no two-step echo from any prescribed positive-mass atom. -/
theorem ae_noEscape_eventually_twoStep_atom_safe
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr : 0 < μ.real {ω | X 0 ω = r}) :
    ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      ∀ᶠ n in atTop, twoStepOutput (antidiagState (fun j ↦ X j ω) n) n r r ≤ 1 := by
  filter_upwards [ae_noEscape_eventually_atomRun_safe μ X hX hindep hident r hr] with ω hω
  intro hno
  simpa only [atomRunOutput_two] using hω hno 2

/-- Every fixed finite constant continuation is eventually safe. The cutoff can depend on
the length, so this does not assert safety for growing blocks. -/
def AtomRunSafe (a : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ k, ∀ᶠ n in atTop, atomRunOutput a n r k ≤ 1

/-- The geometric witness refuting deterministic no-escape is ruled out by the new
probabilistic constraint whenever zero has positive mass. -/
theorem not_atomRunSafe_geometricNoEscape_zero : ¬AtomRunSafe geometricNoEscape 0 := by
  intro h
  have he : ∀ n, atomRunOutput geometricNoEscape n 0 2 = n := by
    intro n
    rw [atomRunOutput_two, twoStepOutput_eq_diag]
    exact diag_geometricPair_zero_zero n
  have hs : ∀ᶠ n : ℕ in atTop, n ≤ 1 := by simpa only [he] using h 2
  obtain ⟨n, hn, hn'⟩ := (hs.and (eventually_ge_atTop 2)).exists
  omega

/-- The constant-run constraint holds simultaneously for all atoms of the common law. -/
theorem ae_noEscape_atomRunSafe_all
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      ∀ r, 0 < μ.real {ω | X 0 ω = r} → AtomRunSafe (fun j ↦ X j ω) r := by
  have hall : ∀ r, ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      0 < μ.real {ω | X 0 ω = r} → AtomRunSafe (fun j ↦ X j ω) r := by
    intro r
    by_cases hr : 0 < μ.real {ω | X 0 ω = r}
    · filter_upwards [ae_noEscape_eventually_atomRun_safe μ X hX hindep hident r hr]
        with ω hω
      exact fun hno _ ↦ hω hno
    · exact Eventually.of_forall fun _ _ h ↦ (hr h).elim
  filter_upwards [ae_all_iff.2 hall] with ω hω
  exact fun hno r hr ↦ hω r hno hr

/-- **Open reciprocal crux after the atom-run reduction (open).** On failure paths
that pass every fixed constant-run test from the support of the law, prove reciprocal
divergence. The intended mechanism is a quantitative relation between full antidiagonal mass
and the length of a run needed to expose an echo. No such uniform estimate is proved here;
fixed-length eventual safety cannot be substituted for a growing-length estimate. -/
def AtomRunSafeReciprocalCrux
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℕ) : Prop :=
  ∀ᵐ ω ∂μ,
    (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
    (∀ r, 0 < μ.real {ω | X 0 ω = r} → AtomRunSafe (fun j ↦ X j ω) r) →
    ¬Summable (fun n ↦ (1 : ℝ) / (antidiagProcess X n ω + 2))

/-- **Refined reciprocal reduction for T1.** The remaining reciprocal estimate may assume,
in addition to no escape, eventual safety under every fixed constant run from every atom in
the support of the input law. No new hypothesis on the law is introduced. -/
theorem heavyTail_diag_escapes_of_atomRunSafe_reciprocal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (hrecip : AtomRunSafeReciprocalCrux μ X) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  apply heavyTail_diag_escapes_of_not_summable_antidiag_on_noEscape
    μ X hX hindep hident c hc htail
  filter_upwards [hrecip, ae_noEscape_atomRunSafe_all μ X hX hindep hident] with ω hr hs
  exact fun hno ↦ hr hno (hs hno)

/-- **Vacuity signpost for the failure-localized interface.** Under the heavy-tail hypotheses,
`AtomRunSafeReciprocalCrux` is equivalent to the desired escape conclusion. Its reverse direction
uses no reciprocal estimate: almost-sure escape simply makes the no-escape antecedent false.
Therefore the interface records an intended proof mechanism but is not itself a narrower target. -/
theorem atomRunSafe_reciprocal_iff_diag_escapes
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω}) :
    AtomRunSafeReciprocalCrux μ X ↔
      ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
        diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  constructor
  · exact heavyTail_diag_escapes_of_atomRunSafe_reciprocal
      μ X hX hindep hident c hc htail
  · intro hescape
    filter_upwards [hescape] with ω hω
    exact fun hno ↦ (hno hω).elim

end
end LeanFormalizations.Gilbreath
