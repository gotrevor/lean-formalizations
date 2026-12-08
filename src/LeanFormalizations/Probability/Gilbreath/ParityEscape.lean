/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.WordTrials

/-!
# Escape for laws concentrated on one parity class

An eventually zero diagonal forces an entire row to vanish. If the input contains
arbitrarily long runs of a fixed value, such a vanishing row forces the input to be
constant. Independent inputs with two positive-mass atoms therefore cannot have an
eventually zero diagonal. For a law supported on one parity class, all positive-depth
entries are even, so this already gives the escape conclusion of T1.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

/-- A constant input has zero entries at every positive depth. -/
theorem row_const_succ (r i j : ℕ) : row (fun _ ↦ r) (i + 1) j = 0 := by
  induction i generalizing j with
  | zero => simp [row_succ]
  | succ i ih => rw [row_succ, ih, ih, Nat.dist_self]

/-- Zeros on an entire diagonal tail propagate to the whole southeast region. -/
theorem row_eq_zero_of_diag_tail_zero (a : ℕ → ℕ) (N : ℕ)
    (h : ∀ i, N ≤ i → diag a i = 0) :
    ∀ j i, N ≤ i → row a i j = 0 := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
      intro i hi
      have hz := ih (i + 1) (by omega)
      rw [row_succ, ih i hi, Nat.dist_zero_left] at hz
      exact hz

/-- If the next row vanishes, this row is constant along columns. -/
theorem row_eq_diag_of_succ_row_zero (a : ℕ → ℕ) (i : ℕ)
    (h : ∀ j, row a (i + 1) j = 0) : ∀ j, row a i j = diag a i := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      have he := Nat.eq_of_dist_eq_zero (h j)
      exact he.symm.trans ih

/-- A constant block of length `i+2` kills the depth-`i+1` entry at its start. -/
theorem row_eq_zero_of_constant_block (a : ℕ → ℕ) (r i n : ℕ)
    (h : ∀ j, j ≤ i + 1 → a (n + j) = r) : row a (i + 1) n = 0 := by
  rw [row_congr a (fun _ ↦ r) (i + 1) n]
  · exact row_const_succ r i n
  · intro j hj hj'
    simpa [Nat.add_sub_of_le hj] using h (j - n) (by omega)

/-- A vanishing row is incompatible with nonconstant inputs containing arbitrarily long
constant blocks of one prescribed value. The length may depend on the row depth. -/
theorem eq_const_of_row_zero_of_constant_blocks (a : ℕ → ℕ) (r : ℕ)
    (hblocks : ∀ k, ∃ n, ∀ j, j ≤ k → a (n + j) = r) (N : ℕ)
    (hzero : ∀ j, row a N j = 0) : ∀ j, a j = r := by
  induction N with
  | zero =>
      obtain ⟨n, hn⟩ := hblocks 0
      have hr := hn 0 le_rfl
      simp only [Nat.add_zero] at hr
      intro j
      exact (hzero j).trans ((hzero n).symm.trans hr)
  | succ N ih =>
      have hc := row_eq_diag_of_succ_row_zero a N hzero
      cases N with
      | zero =>
          obtain ⟨n, hn⟩ := hblocks 0
          have hr := hn 0 le_rfl
          simp only [Nat.add_zero] at hr
          exact fun j ↦ (hc j).trans ((hc n).symm.trans hr)
      | succ N =>
          apply ih
          obtain ⟨n, hn⟩ := hblocks (N + 1)
          have hz := row_eq_zero_of_constant_block a r N n hn
          exact fun j ↦ (hc j).trans ((hc n).symm.trans hz)

/-- **Deterministic rigidity.** An eventually zero diagonal and arbitrarily long constant
blocks force the whole input to equal the block value. -/
theorem eq_const_of_eventually_diag_zero (a : ℕ → ℕ) (r : ℕ)
    (hblocks : ∀ k, ∃ n, ∀ j, j ≤ k → a (n + j) = r)
    (hzero : ∀ᶠ i in atTop, diag a i = 0) : ∀ j, a j = r := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hzero
  exact eq_const_of_row_zero_of_constant_blocks a r hblocks N
    (fun j ↦ row_eq_zero_of_diag_tail_zero a N hN j N le_rfl)

/-- If all inputs have the same parity, every positive-depth entry is even. -/
theorem row_succ_even_of_same_parity (a : ℕ → ℕ) (p : ℕ)
    (h : ∀ j, a j % 2 = p) (i j : ℕ) : row a (i + 1) j % 2 = 0 := by
  induction i generalizing j with
  | zero =>
      simp only [row_succ, row_zero, Nat.dist]
      have h₁ := h j
      have h₂ := h (j + 1)
      omega
  | succ i ih =>
      rw [row_succ, Nat.dist]
      have h₁ := ih j
      have h₂ := ih (j + 1)
      omega

noncomputable section

/-- Every positive-mass atom occurs in arbitrarily long consecutive blocks, almost surely.
The stronger conclusion gives infinitely many endpoints for each prescribed block length. -/
theorem ae_frequently_constant_block
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr : 0 < μ.real {ω | X 0 ω = r}) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, k ≤ n ∧ ∀ j, j ≤ k → X (n - j) ω = r := by
  induction k with
  | zero =>
      have ht := ae_frequently_predictable_atom μ X hX hindep hident r hr
        (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
      filter_upwards [ht] with ω hω
      have hf := hω (Frequently.of_forall (fun _ ↦ Set.mem_univ _))
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, _, hx⟩ := frequently_atTop.1 hf N
      refine ⟨n + 1, by omega, by omega, ?_⟩
      intro j hj
      have hj0 : j = 0 := by omega
      simpa [hj0] using hx
  | succ k ih =>
      let A : ℕ → Set Ω := fun n ↦ {ω | k ≤ n ∧ ∀ j, j ≤ k → X (n - j) ω = r}
      have hA : ∀ n, MeasurableSet[Filtration.natural X
          (fun i ↦ (hX i).stronglyMeasurable) n] (A n) := by
        intro n
        change MeasurableSet[Filtration.natural X
          (fun i ↦ (hX i).stronglyMeasurable) n] ({_ω : Ω | k ≤ n} ∩
          {ω | ∀ j, j ≤ k → X (n - j) ω = r})
        apply MeasurableSet.inter (MeasurableSet.const _)
        simp only [Set.ofPred_forall]
        apply MeasurableSet.iInter
        intro j
        apply MeasurableSet.iInter
        intro _hj
        have hm := Filtration.stronglyAdapted_natural
          (fun i ↦ (hX i).stronglyMeasurable) (n - j)
        exact ((Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)).mono
          (Nat.sub_le n j)) _ (hm.measurable (measurableSet_singleton r))
      have ht := ae_frequently_predictable_atom μ X hX hindep hident r hr A hA
      filter_upwards [ih, ht] with ω hi htω
      have hf := htω hi
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, ⟨hkn, hrun⟩, hx⟩ := frequently_atTop.1 hf N
      refine ⟨n + 1, by omega, by omega, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hx
      | succ j => simpa using hrun j (by omega)

/-- The input has constant blocks of every finite length, simultaneously almost surely. -/
theorem ae_constant_blocks
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r : ℕ) (hr : 0 < μ.real {ω | X 0 ω = r}) :
    ∀ᵐ ω ∂μ, ∀ k, ∃ n, ∀ j, j ≤ k → X (n + j) ω = r := by
  have hall := ae_all_iff.2 fun k ↦
    ae_frequently_constant_block μ X hX hindep hident r hr k
  filter_upwards [hall] with ω hω
  intro k
  obtain ⟨n, hn, hrun⟩ := (hω k).exists
  refine ⟨n - k, ?_⟩
  intro j hj
  have h := hrun (k - j) (Nat.sub_le k j)
  rwa [show n - (k - j) = n - k + j by omega] at h

/-- **Nonzero diagonal entries recur for every nontrivial i.i.d. law on naturals.** Two
distinct positive-mass atoms suffice; no tail hypothesis or parity condition is needed. -/
theorem ae_frequently_diag_ne_zero_of_two_atoms
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s}) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ≠ 0 := by
  filter_upwards [ae_constant_blocks μ X hX hindep hident r hr,
    ae_constant_blocks μ X hX hindep hident s hs] with ω hbr hbs
  by_contra hf
  have hz : ∀ᶠ n in atTop, diag (fun j ↦ X j ω) n = 0 := by
    simpa using Filter.not_frequently.mp hf
  have hc := eq_const_of_eventually_diag_zero (fun j ↦ X j ω) r hbr hz
  obtain ⟨n, hn⟩ := hbs 0
  have he := hn 0 le_rfl
  simp only [Nat.add_zero] at he
  exact hrs ((hc n).symm.trans he)

/-- **T1's conclusion for any nontrivial law supported on one parity class.** The inputs
may all be even or all be odd; no quantitative tail lower bound is needed in this case. -/
theorem ae_diag_escapes_of_same_parity_two_atoms
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (p : ℕ) (hparity : ∀ᵐ ω ∂μ, X 0 ω % 2 = p)
    (r s : ℕ) (hrs : r ≠ s)
    (hr : 0 < μ.real {ω | X 0 ω = r}) (hs : 0 < μ.real {ω | X 0 ω = s}) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  have hp : ∀ᵐ ω ∂μ, ∀ j, X j ω % 2 = p := ae_all_iff.2 fun j ↦
    (hident j).symm.ae_snd (p := fun x : ℕ ↦ x % 2 = p) MeasurableSet.of_discrete hparity
  filter_upwards [hp, ae_frequently_diag_ne_zero_of_two_atoms μ X hX hindep hident
    r s hrs hr hs] with ω hpω hf
  apply (hf.and_eventually (eventually_ge_atTop 1)).mono
  intro n ⟨hn, hn1⟩
  cases n with
  | zero => omega
  | succ n =>
      have he := row_succ_even_of_same_parity (fun j ↦ X j ω) p hpω n 0
      change diag (fun j ↦ X j ω) (n + 1) % 2 = 0 at he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega

/-- A positive tail of a natural-valued random variable contains a positive-mass atom. -/
theorem exists_pos_atom_ge_of_tail_pos
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℕ) (k : ℕ) (hk : 0 < μ.real {ω | k ≤ Y ω}) :
    ∃ r, k ≤ r ∧ 0 < μ.real {ω | Y ω = r} := by
  by_contra h
  have hzero : ∀ r, k ≤ r → μ {ω | Y ω = r} = 0 := by
    intro r hr
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    apply le_antisymm _ measureReal_nonneg
    exact le_of_not_gt fun hp ↦ h ⟨r, hr, hp⟩
  have hu : {ω | k ≤ Y ω} = ⋃ r : {r : ℕ // k ≤ r}, {ω | Y ω = r.val} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hω
      exact ⟨⟨Y ω, hω⟩, rfl⟩
    · rintro ⟨r, hr⟩
      exact hr.symm ▸ r.property
  have hz : μ {ω | k ≤ Y ω} = 0 := by
    rw [hu]
    exact measure_iUnion_null fun r ↦ hzero r.val r.property
  have hzr : μ.real {ω | k ≤ Y ω} = 0 := (measureReal_eq_zero_iff (by finiteness)).mpr hz
  linarith

/-- The T1 tail hypothesis supplies two distinct atoms; no density assumption is used. -/
theorem heavyTail_has_two_atoms
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℕ) (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ Y ω}) :
    ∃ r s, r < s ∧ 0 < μ.real {ω | Y ω = r} ∧ 0 < μ.real {ω | Y ω = s} := by
  obtain ⟨r, _, hr⟩ := exists_pos_atom_ge_of_tail_pos μ Y 0 (by simp)
  have ht : 0 < μ.real {ω | r + 1 ≤ Y ω} :=
    lt_of_lt_of_le (div_pos hc (by positivity)) (htail (r + 1) (by omega))
  obtain ⟨s, hs, hspos⟩ := exists_pos_atom_ge_of_tail_pos μ Y (r + 1) ht
  exact ⟨r, s, by omega, hr, hspos⟩

/-- **The parity-concentrated part of T1.** All original probability and tail
hypotheses are retained; the additional hypothesis isolates the now-proved case. -/
theorem heavyTail_diag_escapes_of_same_parity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (p : ℕ) (hparity : ∀ᵐ ω ∂μ, X 0 ω % 2 = p) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  obtain ⟨r, s, hrs, hr, hs⟩ := heavyTail_has_two_atoms μ (X 0) c hc htail
  exact ae_diag_escapes_of_same_parity_two_atoms μ X hX hindep hident p hparity
    r s hrs.ne hr hs

/-- **Reduction of T1 to laws giving positive mass to both parities.** The supplied
remaining proof may use both strict inequalities. All parity-concentrated laws are
discharged by rigidity, including sparse laws with no zero atom. -/
theorem heavyTail_diag_escapes_of_both_parities
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (hmixed : 0 < μ.real {ω | X 0 ω % 2 = 0} →
      0 < μ.real {ω | X 0 ω % 2 = 1} →
      ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  by_cases h₀ : 0 < μ.real {ω | X 0 ω % 2 = 0}
  · by_cases h₁ : 0 < μ.real {ω | X 0 ω % 2 = 1}
    · exact hmixed h₀ h₁
    · have hz : μ {ω | X 0 ω % 2 = 1} = 0 :=
        (measureReal_eq_zero_iff (by finiteness)).mp
          (le_antisymm (le_of_not_gt h₁) measureReal_nonneg)
      have hp : ∀ᵐ ω ∂μ, X 0 ω % 2 = 0 := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hω
        change X 0 ω % 2 ≠ 1 at hω
        omega
      exact heavyTail_diag_escapes_of_same_parity μ X hX hindep hident c hc htail 0 hp
  · have hz : μ {ω | X 0 ω % 2 = 0} = 0 :=
      (measureReal_eq_zero_iff (by finiteness)).mp
        (le_antisymm (le_of_not_gt h₀) measureReal_nonneg)
    have hp : ∀ᵐ ω ∂μ, X 0 ω % 2 = 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hω
      change X 0 ω % 2 ≠ 0 at hω
      omega
    exact heavyTail_diag_escapes_of_same_parity μ X hX hindep hident c hc htail 1 hp

/-- **Remaining reciprocal crux (open).** It is enough to prove the existing
atom-run reciprocal estimate for laws with positive mass on both parity classes. The
parity hypotheses may supply cancellations in wake blocks; no quantitative estimate is
claimed here, and their masses need not be uniformly bounded below across laws. -/
def MixedParityAtomRunSafeReciprocalCrux
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℕ) : Prop :=
  0 < μ.real {ω | X 0 ω % 2 = 0} → 0 < μ.real {ω | X 0 ω % 2 = 1} →
    AtomRunSafeReciprocalCrux μ X

/-- **Refined T1 reduction.** The reciprocal estimate only needs to handle the case of
positive mass on both parities; parity-concentrated laws are already proved. -/
theorem heavyTail_diag_escapes_of_mixedParity_atomRunSafe_reciprocal
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω})
    (hrecip : MixedParityAtomRunSafeReciprocalCrux μ X) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  apply heavyTail_diag_escapes_of_both_parities μ X hX hindep hident c hc htail
  intro h₀ h₁
  exact heavyTail_diag_escapes_of_atomRunSafe_reciprocal μ X hX hindep hident c hc htail
    (hrecip h₀ h₁)

/-- **The crux is equivalent to T1.** Under the T1 hypotheses, the named mixed-parity
failure-path crux is logically equivalent to T1 itself. The forward implication is the proved
reduction above. The reverse implication is vacuous on the almost-sure escape set. Thus this
open `Prop` is a useful description of the intended reciprocal mechanism, but it is not a
strictly narrower theorem and must not be counted as such. -/
theorem mixedParity_atomRunSafe_reciprocal_iff_diag_escapes
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω}) :
    MixedParityAtomRunSafeReciprocalCrux μ X ↔
      ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
        diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ) := by
  constructor
  · exact heavyTail_diag_escapes_of_mixedParity_atomRunSafe_reciprocal
      μ X hX hindep hident c hc htail
  · intro hescape _ _
    filter_upwards [hescape] with ω hω
    exact fun hno ↦ (hno hω).elim

end
end LeanFormalizations.Gilbreath
