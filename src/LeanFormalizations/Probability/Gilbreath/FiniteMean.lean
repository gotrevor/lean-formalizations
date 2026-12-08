/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CHT
import LeanFormalizations.Probability.Gilbreath.StatementInfMean

/-! # Finite-mean inputs and the hypotheses of CHT -/

namespace LeanFormalizations.Gilbreath

universe u

open MeasureTheory ProbabilityTheory Filter

noncomputable section

/-- Repeating each survival probability a fixed positive number of times preserves
summability. This avoids any regularity assumption on the natural-valued law. -/
theorem summable_natTail_div
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℕ) (hmean : Summable (natTail μ Y)) (m : ℕ) [NeZero m] :
    Summable (fun n ↦ natTail μ Y (n / m)) := by
  have ha : Antitone (fun n ↦ natTail μ Y (n / m)) :=
    (antitone_natTail μ Y).comp_monotone (fun _ _ h ↦ Nat.div_le_div_right h)
  apply (summable_indicator_mod_iff ha (0 : ZMod m)).mp
  have hs : Summable (fun n ↦ natTail μ Y ((m * n + 0) / m)) := by
    simpa only [Nat.add_zero, Nat.mul_div_right _ (NeZero.pos m)] using hmean
  simpa only [Nat.cast_zero] using
    (summable_indicator_mod_iff_summable m 0 (fun n ↦ natTail μ Y (n / m))).mpr hs

/-- Finite mean makes the probabilities of exceeding any positive linear bound
summable, for identically distributed natural-valued inputs. -/
theorem summable_prob_gt_linear_of_finiteMean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}))
    (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ μ.real {ω | δ * (n + 1) < (X n ω : ℝ)}) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hmpos : 0 < m := by exact_mod_cast ((one_div_pos.mpr hδ).trans hm)
  letI : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  have hscale : 1 ≤ δ * (m : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hm
    nlinarith
  apply (summable_natTail_div μ (X 0) hmean m).of_nonneg_of_le
    (fun _ ↦ measureReal_nonneg)
  intro n
  have hid : μ.real {ω | n / m ≤ X n ω} = natTail μ (X 0) (n / m) :=
    congrArg ENNReal.toReal ((hident n).measure_mem_eq (measurableSet_Ici))
  rw [← hid]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have hdiv : (n / m : ℕ) * m ≤ n := Nat.div_mul_le_self n m
  have hdiv' : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast hdiv
  have hq : ((n / m : ℕ) : ℝ) ≤ δ * (n + 1) := by
    have := mul_nonneg (show 0 ≤ ((n / m : ℕ) : ℝ) by positivity)
      (sub_nonneg.mpr hscale)
    nlinarith [mul_le_mul_of_nonneg_left hdiv' hδ.le]
  have : ((n / m : ℕ) : ℝ) ≤ (X n ω : ℝ) := hq.trans (le_of_lt hω)
  exact_mod_cast this

/-- First Borel–Cantelli supplies CHT's sublinear-input hypothesis. Independence
is not needed for this step. -/
theorem ae_eventually_le_linear_of_finiteMean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hmean : Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω}))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (X n ω : ℝ) ≤ δ * (n + 1) := by
  have hs := summable_prob_gt_linear_of_finiteMean μ X hident hmean δ hδ
  have ht : (∑' n : ℕ, μ {ω | δ * (n + 1) < (X n ω : ℝ)}) ≠ ⊤ :=
    by simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using hs.tsum_ofReal_ne_top
  simpa only [Set.mem_ofPred_eq, not_lt] using ae_eventually_notMem ht

/-- A set missing an atom loses at least that atom's mass. -/
theorem prob_int_mem_le_one_sub_atom
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℕ) (hY : Measurable Y) (r : ℕ) (A : Set ℤ) (hr : (r : ℤ) ∉ A) :
    μ.real {ω | (Y ω : ℤ) ∈ A} ≤ 1 - μ.real {ω | Y ω = r} := by
  have hs : {ω | (Y ω : ℤ) ∈ A} ⊆ {ω | Y ω = r}ᶜ := by
    intro ω hω he
    change (Y ω : ℤ) ∈ A at hω
    change Y ω = r at he
    exact hr (by simpa only [he] using hω)
  have hc := measureReal_mono (μ := μ) hs
  rwa [measureReal_compl (measurableSet_eq_fun hY measurable_const), probReal_univ] at hc

/-- Every 2-separated set misses one of two consecutive atoms. -/
theorem prob_twoSeparated_le_of_adjacent
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℕ) (hY : Measurable Y) (k : ℕ) (A : Set ℤ) (hA : TwoSeparated A) :
    μ.real {ω | (Y ω : ℤ) ∈ A} ≤
      1 - min (μ.real {ω | Y ω = k}) (μ.real {ω | Y ω = k + 1}) := by
  by_cases hk : (k : ℤ) ∈ A
  · have hk' : ((k + 1 : ℕ) : ℤ) ∉ A := by simpa using hA k hk
    exact (prob_int_mem_le_one_sub_atom μ Y hY (k + 1) A hk').trans
      (sub_le_sub_left (min_le_right _ _) _)
  · exact (prob_int_mem_le_one_sub_atom μ Y hY k A hk).trans
      (sub_le_sub_left (min_le_left _ _) _)

/-- A natural-valued random variable almost surely takes a positive-mass value. -/
theorem ae_nat_atom_pos
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℕ) : ∀ᵐ ω ∂μ, 0 < μ.real {η | Y η = Y ω} := by
  have h (k : ℕ) : ∀ᵐ ω ∂μ, Y ω = k → 0 < μ.real {η | Y η = k} := by
    by_cases hk : 0 < μ.real {η | Y η = k}
    · exact ae_of_all _ (fun _ _ ↦ hk)
    · have hz : μ {η | Y η = k} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
          (le_antisymm (le_of_not_gt hk) measureReal_nonneg)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hω he
      exact (hω he).elim
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact hω (Y ω) rfl

/-- The uniform gap from probability one on 2-separated sets holds exactly when
the natural law has consecutive atoms. This verifies the support step in the
i.i.d. specialization of CHT. -/
theorem exists_twoSeparated_gap_iff_adjacent_atoms
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℕ) (hY : Measurable Y) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ A : Set ℤ, TwoSeparated A →
      μ.real {ω | (Y ω : ℤ) ∈ A} ≤ 1 - ε) ↔
      ∃ k, 0 < μ.real {ω | Y ω = k} ∧ 0 < μ.real {ω | Y ω = k + 1} := by
  constructor
  · rintro ⟨ε, hε, hgap⟩
    by_contra hno
    let A : Set ℤ := (fun k : ℕ ↦ (k : ℤ)) '' {k | 0 < μ.real {ω | Y ω = k}}
    have hA : TwoSeparated A := by
      intro m hm hm'
      obtain ⟨r, hr, hrm⟩ := hm
      obtain ⟨s, hs, hsm⟩ := hm'
      change (r : ℤ) = m at hrm
      change (s : ℤ) = m + 1 at hsm
      change 0 < μ.real {ω | Y ω = r} at hr
      change 0 < μ.real {ω | Y ω = s} at hs
      have he : s = r + 1 := by omega
      exact hno ⟨r, hr, by simpa only [he] using hs⟩
    have hae : ∀ᵐ ω ∂μ, (Y ω : ℤ) ∈ A := by
      filter_upwards [ae_nat_atom_pos μ Y] with ω hω
      exact ⟨Y ω, hω, rfl⟩
    have hprob : μ {ω | (Y ω : ℤ) ∈ A} = 1 :=
      (mem_ae_iff_prob_eq_one (hY (MeasurableSet.of_discrete :
        MeasurableSet {k : ℕ | (k : ℤ) ∈ A}))).mp hae
    have hreal : μ.real {ω | (Y ω : ℤ) ∈ A} = 1 := by
      simp only [measureReal_def, hprob, ENNReal.toReal_one]
    have := hgap A hA
    linarith
  · rintro ⟨k, hk, hk'⟩
    exact ⟨_, lt_min hk hk', prob_twoSeparated_le_of_adjacent μ Y hY k⟩

/-- CHT gives almost-sure eventual binarity for a finite-mean i.i.d. law with
two consecutive positive-mass atoms. -/
theorem ae_eventually_binary_of_finiteMean
    (hCHT : CHTTheoremOneThree.{u})
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hadj : ∃ k, 0 < μ.real {ω | X 0 ω = k} ∧ 0 < μ.real {ω | X 0 ω = k + 1})
    (hmean : Summable (fun k ↦ μ.real {ω | k ≤ X 0 ω})) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, diag (fun n ↦ X n ω) i ∈ ({0, 1} : Set ℕ) := by
  obtain ⟨k, hk, hk'⟩ := hadj
  obtain ⟨δ, hδ, hcht⟩ := hCHT
    (min (μ.real {ω | X 0 ω = k}) (μ.real {ω | X 0 ω = k + 1})) (lt_min hk hk')
  have hsep : ∀ᶠ n in atTop, ∀ A : Set ℤ, TwoSeparated A →
      μ.real {ω | (X n ω : ℤ) ∈ A} ≤
        1 - min (μ.real {ω | X 0 ω = k}) (μ.real {ω | X 0 ω = k + 1}) := by
    apply Eventually.of_forall
    intro n A hA
    have hid := congrArg ENNReal.toReal ((hident n).measure_mem_eq
      (s := {r : ℕ | (r : ℤ) ∈ A}) (Set.to_countable _).measurableSet)
    change μ.real {ω | (X n ω : ℤ) ∈ A} = μ.real {ω | (X 0 ω : ℤ) ∈ A} at hid
    rw [hid]
    exact prob_twoSeparated_le_of_adjacent μ (X 0) (hX 0) k A hA
  have h := hcht μ X hX hindep
    (ae_eventually_le_linear_of_finiteMean μ X hident hmean δ hδ) hsep
  filter_upwards [h] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  apply eventually_atTop.2 ⟨N + 1, ?_⟩
  intro i hi
  have he : i - 1 + 1 = i := by omega
  simpa only [he] using hN (i - 1) (by omega)

end

end LeanFormalizations.Gilbreath
