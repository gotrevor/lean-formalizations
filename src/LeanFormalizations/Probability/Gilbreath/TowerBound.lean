/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.TowerSkeleton
import LeanFormalizations.Probability.Gilbreath.CHT
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# The path-revealed tower bound

For independent natural-valued inputs let `ρ n` bound the mass of every
2-separated set under the law of `X n`.  Chase–Hunter–Tao (arXiv:2607.08712,
Lemma 4.3) bound the probability that a fixed tower is attained by
`(∏ ρ)^(1/2)`: they reveal the inputs in a fixed order and keep the larger of
the left and right shadows.

Here the inputs are revealed along the tower's own path.  The revealed set is
always an interval, so the newest input is an end of the window of the next
path entry, and CHT's separation lemma applies at every step.  Each path
entry therefore costs its own fresh factor, and a tower costs the full
product `∏ ρ`.

* `measureReal_fresh_twoSeparated_le`: the one-input conditioning step.
* `measureReal_tower_le`: the tower recursion, summed by a generating
  function, gives `c ^ (D - d) * (∏ ρ) / x ^ (i + 1)`.
* `measureReal_diag_nonbinary_le`: the resulting bound for a nonbinary
  diagonal entry with inputs bounded by `D`.
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory ProbabilityTheory Finset

/-- Extend a tuple indexed by a finite set of coordinates by zero. -/
private def extTuple (S : Finset ℕ) (w : S → ℕ) (j : ℕ) : ℕ :=
  if h : j ∈ S then w ⟨j, h⟩ else 0

private theorem extTuple_mem (S : Finset ℕ) (w : S → ℕ) (j : ℕ) (hj : j ∈ S) :
    extTuple S w j = w ⟨j, hj⟩ := by
  unfold extTuple
  rw [dite_eq_left hj]

/-- **One fresh input.**  Let `P` depend only on the inputs in `S`, and let
`Q` depend only on those and one further input `e`, in such a way that for
frozen other inputs no two consecutive values of input `e` both satisfy `Q`.
Then `Q` costs at most the 2-separated mass bound of `X e`.

This is CHT's conditioning step with an arbitrary finite set of frozen
inputs; no order on the indices is used. -/
theorem measureReal_fresh_twoSeparated_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (S : Finset ℕ) (e : ℕ) (he : e ∉ S) (ρ : ℝ)
    (hρ : ∀ A : Set ℤ, TwoSeparated A → μ.real {ω | (X e ω : ℤ) ∈ A} ≤ ρ)
    (P Q : (ℕ → ℕ) → Prop)
    (hP : ∀ a b : ℕ → ℕ, (∀ j ∈ S, a j = b j) → (P a ↔ P b))
    (hQ : ∀ a b : ℕ → ℕ, (∀ j ∈ insert e S, a j = b j) → (Q a ↔ Q b))
    (hsep : ∀ (a : ℕ → ℕ) (x : ℕ),
      Q (Function.update a e x) → ¬Q (Function.update a e (x + 1))) :
    μ.real {ω | P (fun j ↦ X j ω) ∧ Q (fun j ↦ X j ω)} ≤
      ρ * μ.real {ω | P (fun j ↦ X j ω)} := by
  classical
  have hρ0 : 0 ≤ ρ := by
    have h := hρ ∅ (fun m hm ↦ absurd hm (Set.notMem_empty m))
    simpa using h
  obtain ⟨F, hFmem⟩ : ∃ F : (S → ℕ) → Set Ω,
      ∀ w ω, ω ∈ F w ↔ ∀ j ∈ S, X j ω = extTuple S w j :=
    ⟨fun w ↦ {ω | ∀ j ∈ S, X j ω = extTuple S w j}, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨A, hAmem⟩ : ∃ A : (S → ℕ) → Set ℕ,
      ∀ w x, x ∈ A w ↔ Q (Function.update (extTuple S w) e x) :=
    ⟨fun w ↦ {x | Q (Function.update (extTuple S w) e x)}, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : (S → ℕ) → Set Ω, ∀ w, G w = X e ⁻¹' A w :=
    ⟨fun w ↦ X e ⁻¹' A w, fun _ ↦ rfl⟩
  have hFeq : ∀ w, F w = ⋂ j ∈ S, X j ⁻¹' {extTuple S w j} := by
    intro w
    ext ω
    rw [hFmem]
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  have hFmeas : ∀ w, MeasurableSet (F w) := by
    intro w
    rw [hFeq]
    exact Finset.measurableSet_biInter S (fun j _ ↦ hX j (measurableSet_singleton _))
  have hmul : ∀ w, μ (F w ∩ G w) = μ (F w) * μ (G w) := by
    intro w
    obtain ⟨s, hse, hsne⟩ : ∃ s : ℕ → Set Ω, s e = G w ∧
        ∀ i, i ≠ e → s i = X i ⁻¹' {extTuple S w i} :=
      ⟨fun i ↦ if i = e then G w else X i ⁻¹' {extTuple S w i},
        ite_eq_left rfl, fun i hi ↦ ite_eq_right hi⟩
    have hs : ∀ i, MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (s i) := by
      intro i
      by_cases hi : i = e
      · subst hi
        rw [hse, hGdef]
        exact ⟨A w, MeasurableSet.of_discrete, rfl⟩
      · rw [hsne i hi]
        exact ⟨{extTuple S w i}, measurableSet_singleton _, rfl⟩
    have h1 := hindep.meas_biInter (S := insert e S) (s := s) (fun i _ ↦ hs i)
    have h2 := hindep.meas_biInter (S := S) (s := s) (fun i _ ↦ hs i)
    have hFs : F w = ⋂ i ∈ S, s i := by
      rw [hFeq]
      refine Set.iInter₂_congr (fun i hi ↦ ?_)
      exact (hsne i (fun h ↦ he (h ▸ hi))).symm
    rw [Finset.prod_insert he, Finset.set_biInter_insert, hse, ← h2, ← hFs] at h1
    rw [Set.inter_comm, h1, mul_comm]
  have hmemF : ∀ ω, ω ∈ F (fun j : S ↦ X j ω) := by
    intro ω
    refine (hFmem (fun j : S ↦ X j ω) ω).mpr (fun j hj ↦ ?_)
    rw [extTuple_mem S _ j hj]
  have hPF : ∀ w ω, ω ∈ F w → (P (fun j ↦ X j ω) ↔ P (extTuple S w)) := by
    intro w ω hω
    exact hP _ _ (fun j hj ↦ (hFmem w ω).mp hω j hj)
  have hQF : ∀ w ω, ω ∈ F w → (Q (fun j ↦ X j ω) ↔ ω ∈ G w) := by
    intro w ω hω
    rw [hGdef, Set.mem_preimage, hAmem]
    apply hQ
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · rw [Function.update_self]
    · have hne : j ≠ e := fun h ↦ he (h ▸ hjS)
      rw [Function.update_of_ne hne]
      exact (hFmem w ω).mp hω j hjS
  have hG : ∀ w, μ (G w) ≤ ENNReal.ofReal ρ := by
    intro w
    have hsep' : TwoSeparated {z : ℤ | ∃ x : ℕ, (x : ℤ) = z ∧ x ∈ A w} := by
      rintro m ⟨x, rfl, hx⟩ ⟨y, hy, hy'⟩
      have hyx : y = x + 1 := by exact_mod_cast hy
      subst hyx
      exact hsep (extTuple S w) x ((hAmem w x).mp hx) ((hAmem w (x + 1)).mp hy')
    have h := hρ _ hsep'
    have he' : {ω | (X e ω : ℤ) ∈ {z : ℤ | ∃ x : ℕ, (x : ℤ) = z ∧ x ∈ A w}} = G w := by
      rw [hGdef]
      ext ω
      constructor
      · rintro ⟨x, hx, hxA⟩
        have hxe : x = X e ω := by exact_mod_cast hx
        subst hxe
        exact hxA
      · intro hω
        exact ⟨X e ω, rfl, hω⟩
    rw [he'] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (G w))]
    exact ENNReal.ofReal_le_ofReal h
  obtain ⟨B, hBpos, hBneg⟩ : ∃ B : (S → ℕ) → Set Ω,
      (∀ w, P (extTuple S w) → B w = F w) ∧ (∀ w, ¬P (extTuple S w) → B w = ∅) :=
    ⟨fun w ↦ if P (extTuple S w) then F w else ∅,
      fun w hp ↦ ite_eq_left hp, fun w hp ↦ ite_eq_right hp⟩
  have hBF : ∀ w ω, ω ∈ B w → P (extTuple S w) ∧ ω ∈ F w := by
    intro w ω hω
    by_cases hp : P (extTuple S w)
    · rw [hBpos w hp] at hω
      exact ⟨hp, hω⟩
    · rw [hBneg w hp] at hω
      exact absurd hω (Set.notMem_empty ω)
  have hsub : {ω | P (fun j ↦ X j ω) ∧ Q (fun j ↦ X j ω)} ⊆ ⋃ w, (B w ∩ G w) := by
    rintro ω ⟨hp, hq⟩
    refine Set.mem_iUnion.mpr ⟨fun j : S ↦ X j ω, ?_, ?_⟩
    · have hp' := (hPF (fun j : S ↦ X j ω) ω (hmemF ω)).mp hp
      rw [hBpos _ hp']
      exact hmemF ω
    · exact (hQF (fun j : S ↦ X j ω) ω (hmemF ω)).mp hq
  have hBsub : (⋃ w, B w) ⊆ {ω | P (fun j ↦ X j ω)} := by
    intro ω hω
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hω
    obtain ⟨hp, hF⟩ := hBF w ω hw
    exact (hPF w ω hF).mpr hp
  have hBmeas : ∀ w, MeasurableSet (B w) := by
    intro w
    by_cases hp : P (extTuple S w)
    · rw [hBpos w hp]
      exact hFmeas w
    · rw [hBneg w hp]
      exact MeasurableSet.empty
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro w w' hne
    apply Set.disjoint_left.mpr
    intro ω hω hω'
    apply hne
    have h1 := (hFmem w ω).mp (hBF w ω hω).2
    have h2 := (hFmem w' ω).mp (hBF w' ω hω').2
    funext j
    have e1 := h1 j j.2
    have e2 := h2 j j.2
    rw [extTuple_mem S _ j j.2] at e1 e2
    exact e1.symm.trans e2
  have hBG : ∀ w, μ (B w ∩ G w) ≤ ENNReal.ofReal ρ * μ (B w) := by
    intro w
    by_cases hp : P (extTuple S w)
    · rw [hBpos w hp, hmul w, mul_comm]
      gcongr
      exact hG w
    · rw [hBneg w hp, Set.empty_inter, measure_empty]
      exact bot_le
  have hmain : μ {ω | P (fun j ↦ X j ω) ∧ Q (fun j ↦ X j ω)} ≤
      ENNReal.ofReal ρ * μ {ω | P (fun j ↦ X j ω)} :=
    calc μ {ω | P (fun j ↦ X j ω) ∧ Q (fun j ↦ X j ω)}
        ≤ μ (⋃ w, (B w ∩ G w)) := measure_mono hsub
      _ ≤ ∑' w, μ (B w ∩ G w) := measure_iUnion_le _
      _ ≤ ∑' w, ENNReal.ofReal ρ * μ (B w) := tsum_le_tsum hBG
      _ = ENNReal.ofReal ρ * ∑' w, μ (B w) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ρ * μ (⋃ w, B w) := by rw [measure_iUnion hBdisj hBmeas]
      _ ≤ ENNReal.ofReal ρ * μ {ω | P (fun j ↦ X j ω)} := by
        gcongr
  have hfin : ENNReal.ofReal ρ * μ {ω | P (fun j ↦ X j ω)} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  have hreal := ENNReal.toReal_mono hfin hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0] at hreal
  exact hreal

/-- `P` depends only on the inputs with index in `[l, h)`. -/
def WindowDep (P : (ℕ → ℕ) → Prop) (l h : ℕ) : Prop :=
  ∀ a b : ℕ → ℕ, (∀ j, l ≤ j → j < h → a j = b j) → (P a ↔ P b)

section Reveal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
  (ρ : ℕ → ℝ)
  (hρ : ∀ n (A : Set ℤ), TwoSeparated A → μ.real {ω | (X n ω : ℤ) ∈ A} ≤ ρ n)

omit [IsProbabilityMeasure μ] in
include hρ in
/-- The 2-separated mass bounds are nonnegative. -/
theorem twoSeparatedBound_nonneg (n : ℕ) : 0 ≤ ρ n := by
  have h := hρ n ∅ (fun m hm ↦ absurd hm (Set.notMem_empty m))
  simpa using h

include hX hindep hρ in
/-- Extending the revealed window `[l, h)` by the right input `h` and asking
the entry with window `[l, h]` to be `{0, d}`-valued costs `ρ h`. -/
theorem measureReal_step_right (P : (ℕ → ℕ) → Prop) (l h d : ℕ) (hd : 2 ≤ d)
    (hlh : l ≤ h) (hP : WindowDep P l h) :
    μ.real {ω | P (fun j ↦ X j ω) ∧ ZeroOr d (row (fun j ↦ X j ω) (h - l) l)} ≤
      ρ h * μ.real {ω | P (fun j ↦ X j ω)} := by
  apply measureReal_fresh_twoSeparated_le μ X hX hindep (Finset.Ico l h) h (by simp)
    (ρ h) (hρ h) P (fun a ↦ ZeroOr d (row a (h - l) l))
  · intro a b hab
    exact hP a b (fun j hj hj' ↦ hab j (Finset.mem_Ico.mpr ⟨hj, hj'⟩))
  · intro a b hab
    rw [row_congr a b (h - l) l (fun j hj hj' ↦ hab j (by
      rw [Finset.mem_insert, Finset.mem_Ico]
      omega))]
  · intro a x hx hx'
    have h1 := row_update_right a h x (h - l) (by omega)
    rw [show h - (h - l) = l by omega] at h1
    exact not_zeroOr_of_dist_one hd h1 hx hx'

include hX hindep hρ in
/-- Extending the revealed window `[l + 1, h)` by the left input `l` and asking
the entry with window `[l, h)` to be `{0, d}`-valued costs `ρ l`. -/
theorem measureReal_step_left (P : (ℕ → ℕ) → Prop) (l h d : ℕ) (hd : 2 ≤ d)
    (hlh : l < h) (hP : WindowDep P (l + 1) h) :
    μ.real {ω | P (fun j ↦ X j ω) ∧ ZeroOr d (row (fun j ↦ X j ω) (h - 1 - l) l)} ≤
      ρ l * μ.real {ω | P (fun j ↦ X j ω)} := by
  apply measureReal_fresh_twoSeparated_le μ X hX hindep (Finset.Ico (l + 1) h) l (by simp)
    (ρ l) (hρ l) P (fun a ↦ ZeroOr d (row a (h - 1 - l) l))
  · intro a b hab
    exact hP a b (fun j hj hj' ↦ hab j (Finset.mem_Ico.mpr ⟨hj, hj'⟩))
  · intro a b hab
    rw [row_congr a b (h - 1 - l) l (fun j hj hj' ↦ hab j (by
      rw [Finset.mem_insert, Finset.mem_Ico]
      omega))]
  · intro a x hx hx'
    exact not_zeroOr_of_dist_one hd (row_update_left a l x (h - 1 - l)) hx hx'

include hX hindep hρ in
/-- A column segment: `t` successive right extensions. -/
theorem measureReal_segment_right (P : (ℕ → ℕ) → Prop) (l h d : ℕ) (hd : 2 ≤ d)
    (hlh : l ≤ h) (hP : WindowDep P l h) (t : ℕ) :
    μ.real {ω | P (fun j ↦ X j ω) ∧
        ∀ u < t, ZeroOr d (row (fun j ↦ X j ω) (h + u - l) l)} ≤
      (∏ u ∈ range t, ρ (h + u)) * μ.real {ω | P (fun j ↦ X j ω)} := by
  induction t with
  | zero => simp
  | succ t ih =>
      let P' : (ℕ → ℕ) → Prop := fun a ↦ P a ∧ ∀ u < t, ZeroOr d (row a (h + u - l) l)
      have hP' : WindowDep P' l (h + t) := by
        intro a b hab
        have h1 := hP a b (fun j hj hj' ↦ hab j hj (by omega))
        have h2 : ∀ u < t, row a (h + u - l) l = row b (h + u - l) l := fun u hu ↦
          row_congr a b _ _ (fun j hj hj' ↦ hab j hj (by omega))
        simp only [P']
        constructor
        · rintro ⟨hp, hz⟩
          exact ⟨h1.mp hp, fun u hu ↦ by rw [← h2 u hu]; exact hz u hu⟩
        · rintro ⟨hp, hz⟩
          exact ⟨h1.mpr hp, fun u hu ↦ by rw [h2 u hu]; exact hz u hu⟩
      have hstep := measureReal_step_right μ X hX hindep ρ hρ P' l (h + t) d hd (by omega) hP'
      have hset : {ω | P (fun j ↦ X j ω) ∧
          ∀ u < t + 1, ZeroOr d (row (fun j ↦ X j ω) (h + u - l) l)} =
          {ω | P' (fun j ↦ X j ω) ∧ ZeroOr d (row (fun j ↦ X j ω) (h + t - l) l)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, P']
        constructor
        · rintro ⟨hp, hz⟩
          exact ⟨⟨hp, fun u hu ↦ hz u (by omega)⟩, hz t (by omega)⟩
        · rintro ⟨⟨hp, hz⟩, hzt⟩
          refine ⟨hp, fun u hu ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | rfl
          · exact hz u h'
          · exact hzt
      rw [hset, prod_range_succ]
      calc μ.real {ω | P' (fun j ↦ X j ω) ∧ ZeroOr d (row (fun j ↦ X j ω) (h + t - l) l)}
          ≤ ρ (h + t) * μ.real {ω | P' (fun j ↦ X j ω)} := hstep
        _ ≤ ρ (h + t) * ((∏ u ∈ range t, ρ (h + u)) * μ.real {ω | P (fun j ↦ X j ω)}) :=
          mul_le_mul_of_nonneg_left ih (twoSeparatedBound_nonneg μ X ρ hρ _)
        _ = (∏ u ∈ range t, ρ (h + u)) * ρ (h + t) * μ.real {ω | P (fun j ↦ X j ω)} := by ring

include hX hindep hρ in
/-- An antidiagonal segment: `t` successive left extensions. -/
theorem measureReal_segment_left (P : (ℕ → ℕ) → Prop) (l h d : ℕ) (hd : 2 ≤ d)
    (hlh : l ≤ h) (hP : WindowDep P l h) (t : ℕ) (ht : t ≤ l) :
    μ.real {ω | P (fun j ↦ X j ω) ∧
        ∀ u < t, ZeroOr d (row (fun j ↦ X j ω) (h - l + u) (l - 1 - u))} ≤
      (∏ u ∈ range t, ρ (l - 1 - u)) * μ.real {ω | P (fun j ↦ X j ω)} := by
  induction t with
  | zero => simp
  | succ t ih =>
      let P' : (ℕ → ℕ) → Prop :=
        fun a ↦ P a ∧ ∀ u < t, ZeroOr d (row a (h - l + u) (l - 1 - u))
      have hP' : WindowDep P' (l - 1 - t + 1) h := by
        intro a b hab
        have h1 := hP a b (fun j hj hj' ↦ hab j (by omega) hj')
        have h2 : ∀ u < t, row a (h - l + u) (l - 1 - u) = row b (h - l + u) (l - 1 - u) :=
          fun u hu ↦ row_congr a b _ _ (fun j hj hj' ↦ hab j (by omega) (by omega))
        simp only [P']
        constructor
        · rintro ⟨hp, hz⟩
          exact ⟨h1.mp hp, fun u hu ↦ by rw [← h2 u hu]; exact hz u hu⟩
        · rintro ⟨hp, hz⟩
          exact ⟨h1.mpr hp, fun u hu ↦ by rw [h2 u hu]; exact hz u hu⟩
      have hstep := measureReal_step_left μ X hX hindep ρ hρ P' (l - 1 - t) h d hd
        (by omega) hP'
      rw [show h - 1 - (l - 1 - t) = h - l + t by omega] at hstep
      have hset : {ω | P (fun j ↦ X j ω) ∧
          ∀ u < t + 1, ZeroOr d (row (fun j ↦ X j ω) (h - l + u) (l - 1 - u))} =
          {ω | P' (fun j ↦ X j ω) ∧
            ZeroOr d (row (fun j ↦ X j ω) (h - l + t) (l - 1 - t))} := by
        ext ω
        simp only [Set.mem_ofPred_eq, P']
        constructor
        · rintro ⟨hp, hz⟩
          exact ⟨⟨hp, fun u hu ↦ hz u (by omega)⟩, hz t (by omega)⟩
        · rintro ⟨⟨hp, hz⟩, hzt⟩
          refine ⟨hp, fun u hu ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | rfl
          · exact hz u h'
          · exact hzt
      rw [hset, prod_range_succ]
      calc μ.real {ω | P' (fun j ↦ X j ω) ∧
            ZeroOr d (row (fun j ↦ X j ω) (h - l + t) (l - 1 - t))}
          ≤ ρ (l - 1 - t) * μ.real {ω | P' (fun j ↦ X j ω)} := hstep
        _ ≤ ρ (l - 1 - t) *
            ((∏ u ∈ range t, ρ (l - 1 - u)) * μ.real {ω | P (fun j ↦ X j ω)}) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (twoSeparatedBound_nonneg μ X ρ hρ _)
        _ = (∏ u ∈ range t, ρ (l - 1 - u)) * ρ (l - 1 - t) *
            μ.real {ω | P (fun j ↦ X j ω)} := by ring

include hX hindep hρ in
/-- One tower level: the `s + 1` entries of its L-shaped path cost the `s + 1`
inputs that the bottom window adds to the window of the vertex above. -/
theorem measureReal_level_le (D i' q d d' s r : ℕ) (hd : 2 ≤ d) (_hr : r ≤ s + 1) :
    μ.real {ω | (Tower (fun j ↦ X j ω) D i' (q + r) d' ∧
          ∀ u < r, ZeroOr d (row (fun j ↦ X j ω) (i' + 1 + u) (q + r - 1 - u))) ∧
          ∀ u < s + 1 - r, ZeroOr d (row (fun j ↦ X j ω) (i' + r + 1 + u) q)} ≤
      (∏ u ∈ range (s + 1 - r), ρ (q + r + i' + 1 + u)) *
        ((∏ u ∈ range r, ρ (q + r - 1 - u)) *
          μ.real {ω | Tower (fun j ↦ X j ω) D i' (q + r) d'}) := by
  let P₀ : (ℕ → ℕ) → Prop := fun a ↦ Tower a D i' (q + r) d'
  have hP₀ : WindowDep P₀ (q + r) (q + r + i' + 1) := by
    intro a b hab
    exact ⟨fun h ↦ h.congr (fun l hl hl' ↦ hab l hl (by omega)),
      fun h ↦ h.congr (fun l hl hl' ↦ (hab l hl (by omega)).symm)⟩
  have hleft := measureReal_segment_left μ X hX hindep ρ hρ P₀ (q + r) (q + r + i' + 1) d hd
    (by omega) hP₀ r (by omega)
  rw [show q + r + i' + 1 - (q + r) = i' + 1 by omega] at hleft
  let P₁ : (ℕ → ℕ) → Prop := fun a ↦ P₀ a ∧
    ∀ u < r, ZeroOr d (row a (i' + 1 + u) (q + r - 1 - u))
  have hP₁ : WindowDep P₁ q (q + r + i' + 1) := by
    intro a b hab
    have h1 := hP₀ a b (fun j hj hj' ↦ hab j (by omega) hj')
    have h2 : ∀ u < r, row a (i' + 1 + u) (q + r - 1 - u) =
        row b (i' + 1 + u) (q + r - 1 - u) :=
      fun u hu ↦ row_congr a b _ _ (fun j hj hj' ↦ hab j (by omega) (by omega))
    simp only [P₁]
    constructor
    · rintro ⟨hp, hz⟩
      exact ⟨h1.mp hp, fun u hu ↦ by rw [← h2 u hu]; exact hz u hu⟩
    · rintro ⟨hp, hz⟩
      exact ⟨h1.mpr hp, fun u hu ↦ by rw [h2 u hu]; exact hz u hu⟩
  have hright := measureReal_segment_right μ X hX hindep ρ hρ P₁ q (q + r + i' + 1) d hd
    (by omega) hP₁ (s + 1 - r)
  have hset : {ω | (Tower (fun j ↦ X j ω) D i' (q + r) d' ∧
        ∀ u < r, ZeroOr d (row (fun j ↦ X j ω) (i' + 1 + u) (q + r - 1 - u))) ∧
        ∀ u < s + 1 - r, ZeroOr d (row (fun j ↦ X j ω) (i' + r + 1 + u) q)} =
      {ω | P₁ (fun j ↦ X j ω) ∧
        ∀ u < s + 1 - r, ZeroOr d (row (fun j ↦ X j ω) (q + r + i' + 1 + u - q) q)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, P₁, P₀]
    refine and_congr Iff.rfl (forall₂_congr (fun u _ ↦ ?_))
    rw [show q + r + i' + 1 + u - q = i' + r + 1 + u by omega]
  rw [hset]
  refine hright.trans ?_
  exact mul_le_mul_of_nonneg_left hleft
    (prod_nonneg (fun u _ ↦ twoSeparatedBound_nonneg μ X ρ hρ _))

/-- The inputs paid by one level together with the window above it are exactly
the bottom window. -/
theorem prod_level_window (f : ℕ → ℝ) (i' q s r : ℕ) (hr : r ≤ s + 1) :
    (∏ u ∈ range (s + 1 - r), f (q + r + i' + 1 + u)) *
      ((∏ u ∈ range r, f (q + r - 1 - u)) * ∏ t ∈ range (i' + 1), f (q + r + t)) =
      ∏ t ∈ range (i' + s + 1 + 1), f (q + t) := by
  have hsplit : i' + s + 1 + 1 = r + (i' + 1) + (s + 1 - r) := by omega
  have e1 := prod_range_add (fun t ↦ f (q + t)) (r + (i' + 1)) (s + 1 - r)
  have e2 := prod_range_add (fun t ↦ f (q + t)) r (i' + 1)
  beta_reduce at e1 e2
  have hrefl : ∏ u ∈ range r, f (q + r - 1 - u) = ∏ u ∈ range r, f (q + u) := by
    rw [← prod_range_reflect (fun u ↦ f (q + u)) r]
    refine prod_congr rfl (fun u hu ↦ ?_)
    have := mem_range.mp hu
    rw [show q + r - 1 - u = q + (r - 1 - u) by omega]
  have h1 : ∏ t ∈ range (i' + 1), f (q + r + t) = ∏ t ∈ range (i' + 1), f (q + (r + t)) :=
    prod_congr rfl (fun t _ ↦ by rw [Nat.add_assoc])
  have h2 : ∏ u ∈ range (s + 1 - r), f (q + r + i' + 1 + u) =
      ∏ u ∈ range (s + 1 - r), f (q + (r + (i' + 1) + u)) :=
    prod_congr rfl (fun u _ ↦ by rw [show q + r + i' + 1 + u = q + (r + (i' + 1) + u) by omega])
  rw [hsplit, e1, e2, hrefl, h1, h2]
  ring

include hX hindep hρ in
/-- **Tower bound.**  Let `c - 1` dominate the level generating function
`∑ (s + 2) x ^ (s + 1)`.  A tower above `(i, q)` with bottom value `d` and
complexity `D` has probability at most `c ^ (D - d) * (∏ ρ) / x ^ (i + 1)`,
where the product runs over the inputs of the window of `(i, q)`.

The full product, rather than its square root, is the gain over CHT
Lemma 4.3.  No bound on the inputs is assumed. -/
theorem measureReal_tower_le (x c : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (hc : 1 ≤ c)
    (hF : ∀ m : ℕ, ∑ s ∈ range m, ((s : ℝ) + 2) * x ^ (s + 1) ≤ c - 1) (D : ℕ) :
    ∀ i q d, 2 ≤ d → d ≤ D →
      μ.real {ω | Tower (fun j ↦ X j ω) D i q d} ≤
        c ^ (D - d) * ((∏ t ∈ range (i + 1), ρ (q + t)) / x ^ (i + 1)) := by
  have hρ0 : ∀ n, 0 ≤ ρ n := twoSeparatedBound_nonneg μ X ρ hρ
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro q d hd hdD
    have hW0 : 0 ≤ ∏ t ∈ range (i + 1), ρ (q + t) := prod_nonneg (fun t _ ↦ hρ0 _)
    have hxi : 0 < x ^ (i + 1) := pow_pos hx0 _
    have hB0 : 0 ≤ (∏ t ∈ range (i + 1), ρ (q + t)) / x ^ (i + 1) :=
      div_nonneg hW0 hxi.le
    generalize hBdef : (∏ t ∈ range (i + 1), ρ (q + t)) / x ^ (i + 1) = B at hB0 ⊢
    let Top : Set Ω := {ω | ∀ t ≤ i, ZeroOr d (row (fun j ↦ X j ω) t q)}
    let Lev : ℕ → ℕ → ℕ → Set Ω := fun s r k ↦
      {ω | (Tower (fun j ↦ X j ω) D (i - s - 1) (q + r) (d + 1 + k) ∧
          ∀ u < r, ZeroOr d (row (fun j ↦ X j ω) (i - s - 1 + 1 + u) (q + r - 1 - u))) ∧
          ∀ u < s + 1 - r, ZeroOr d (row (fun j ↦ X j ω) (i - s - 1 + r + 1 + u) q)}
    have hsub : {ω | Tower (fun j ↦ X j ω) D i q d} ⊆
        Top ∪ ⋃ s ∈ range i, ⋃ r ∈ range (s + 2), ⋃ k ∈ range (D - d), Lev s r k := by
      intro ω hω
      rcases Tower.inv hω with htop | ⟨s, r, d', hs, hr, hdd, hD, hup, hanti, hcol⟩
      · exact Or.inl htop
      · right
        simp only [Set.mem_iUnion, mem_range]
        refine ⟨s, hs, r, by omega, d' - d - 1, by omega, ?_⟩
        simp only [Lev, Set.mem_ofPred_eq]
        rw [show d + 1 + (d' - d - 1) = d' by omega]
        exact ⟨⟨hup, hanti⟩, hcol⟩
    -- the top clause
    have hTop : μ.real Top ≤ B := by
      have h := measureReal_segment_right μ X hX hindep ρ hρ (fun _ ↦ True) q q d hd le_rfl
        (fun _ _ _ ↦ Iff.rfl) (i + 1)
      have hset : Top = {ω | True ∧
          ∀ u < i + 1, ZeroOr d (row (fun j ↦ X j ω) (q + u - q) q)} := by
        ext ω
        simp only [Top, Set.mem_ofPred_eq, true_and]
        constructor
        · intro h u hu
          rw [Nat.add_sub_cancel_left]
          exact h u (by omega)
        · intro h t ht
          have := h t (by omega)
          rwa [Nat.add_sub_cancel_left] at this
      rw [hset]
      refine h.trans ?_
      have huniv : μ.real {ω : Ω | True} = 1 := by simp
      rw [huniv, mul_one, ← hBdef, le_div_iff₀ hxi]
      exact mul_le_of_le_one_right hW0 (pow_le_one₀ hx0.le hx1)
    -- one level
    have hLev : ∀ s < i, ∀ r < s + 2, ∀ k < D - d,
        μ.real (Lev s r k) ≤ c ^ (D - d - 1 - k) * x ^ (s + 1) * B := by
      intro s hs r hr k hk
      have hlev := measureReal_level_le μ X hX hindep ρ hρ D (i - s - 1) q d (d + 1 + k) s r hd
        (by omega)
      have hup := ih (i - s - 1) (by omega) (q + r) (d + 1 + k) (by omega) (by omega)
      have hprod := prod_level_window ρ (i - s - 1) q s r (by omega)
      rw [show i - s - 1 + s + 1 + 1 = i + 1 by omega] at hprod
      have hxs : 0 < x ^ (i - s - 1 + 1) := pow_pos hx0 _
      have hpow : x ^ (i + 1) = x ^ (i - s - 1 + 1) * x ^ (s + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hc0 : 0 ≤ c ^ (D - (d + 1 + k)) := pow_nonneg (by linarith) _
      calc μ.real (Lev s r k)
          ≤ (∏ u ∈ range (s + 1 - r), ρ (q + r + (i - s - 1) + 1 + u)) *
              ((∏ u ∈ range r, ρ (q + r - 1 - u)) *
                μ.real {ω | Tower (fun j ↦ X j ω) D (i - s - 1) (q + r) (d + 1 + k)}) := hlev
        _ ≤ (∏ u ∈ range (s + 1 - r), ρ (q + r + (i - s - 1) + 1 + u)) *
              ((∏ u ∈ range r, ρ (q + r - 1 - u)) *
                (c ^ (D - (d + 1 + k)) *
                  ((∏ t ∈ range (i - s - 1 + 1), ρ (q + r + t)) / x ^ (i - s - 1 + 1)))) := by
            gcongr
            · exact prod_nonneg (fun u _ ↦ hρ0 _)
            · exact prod_nonneg (fun u _ ↦ hρ0 _)
        _ = c ^ (D - (d + 1 + k)) *
              (((∏ u ∈ range (s + 1 - r), ρ (q + r + (i - s - 1) + 1 + u)) *
                ((∏ u ∈ range r, ρ (q + r - 1 - u)) *
                  ∏ t ∈ range (i - s - 1 + 1), ρ (q + r + t))) / x ^ (i - s - 1 + 1)) := by
            ring
        _ = c ^ (D - d - 1 - k) * x ^ (s + 1) * B := by
            rw [hprod, ← hBdef, hpow, show D - (d + 1 + k) = D - d - 1 - k by omega]
            field_simp
    -- sum over the levels
    have hΓ : ∑ k ∈ range (D - d), c ^ (D - d - 1 - k) = ∑ k ∈ range (D - d), c ^ k :=
      sum_range_reflect (fun k ↦ c ^ k) (D - d)
    have hΓ0 : 0 ≤ ∑ k ∈ range (D - d), c ^ k :=
      sum_nonneg (fun k _ ↦ pow_nonneg (by linarith) _)
    have hgeom : (∑ k ∈ range (D - d), c ^ k) * (c - 1) = c ^ (D - d) - 1 := geom_sum_mul c _
    have hsum : ∑ s ∈ range i, ∑ r ∈ range (s + 2), ∑ k ∈ range (D - d), μ.real (Lev s r k) ≤
        (c - 1) * (∑ k ∈ range (D - d), c ^ k) * B := by
      calc ∑ s ∈ range i, ∑ r ∈ range (s + 2), ∑ k ∈ range (D - d), μ.real (Lev s r k)
          ≤ ∑ s ∈ range i, ∑ r ∈ range (s + 2), ∑ k ∈ range (D - d),
              c ^ (D - d - 1 - k) * x ^ (s + 1) * B := by
            refine sum_le_sum (fun s hs ↦ sum_le_sum (fun r hr ↦ sum_le_sum (fun k hk ↦ ?_)))
            exact hLev s (mem_range.mp hs) r (mem_range.mp hr) k (mem_range.mp hk)
        _ = (∑ s ∈ range i, ((s : ℝ) + 2) * x ^ (s + 1)) *
              (∑ k ∈ range (D - d), c ^ k) * B := by
            rw [sum_mul, sum_mul]
            refine sum_congr rfl (fun s _ ↦ ?_)
            rw [sum_const, card_range, nsmul_eq_mul, ← hΓ, ← sum_mul, ← sum_mul]
            push_cast
            ring
        _ ≤ (c - 1) * (∑ k ∈ range (D - d), c ^ k) * B := by
            gcongr
            exact hF i
    calc μ.real {ω | Tower (fun j ↦ X j ω) D i q d}
        ≤ μ.real (Top ∪ ⋃ s ∈ range i, ⋃ r ∈ range (s + 2), ⋃ k ∈ range (D - d), Lev s r k) :=
          measureReal_mono hsub
      _ ≤ μ.real Top +
            μ.real (⋃ s ∈ range i, ⋃ r ∈ range (s + 2), ⋃ k ∈ range (D - d), Lev s r k) :=
          measureReal_union_le _ _
      _ ≤ B + ∑ s ∈ range i, ∑ r ∈ range (s + 2), ∑ k ∈ range (D - d), μ.real (Lev s r k) := by
          refine add_le_add hTop ?_
          refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum (fun s _ ↦ ?_))
          refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum (fun r _ ↦ ?_))
          exact measureReal_biUnion_finset_le _ _
      _ ≤ B + (c - 1) * (∑ k ∈ range (D - d), c ^ k) * B := by linarith
      _ = c ^ (D - d) * B := by
          have : (c - 1) * (∑ k ∈ range (D - d), c ^ k) = c ^ (D - d) - 1 := by
            rw [mul_comm]; exact hgeom
          rw [this]
          ring

include hX hindep hρ in
/-- **Nonbinary diagonal entry.**  If the diagonal entry `diag n` is at least
`2` while the inputs `0, …, n` are bounded by `D`, a tower of complexity `D`
is attained above `(n, 0)`.  Summing the tower bound over its bottom value
gives `c ^ (D - 1) * (∏ ρ) / x ^ (n + 1)`.

This sharpens CHT Proposition 4.1: the product of the 2-separated masses
enters with exponent one, and the inputs need not be bounded off the event. -/
theorem measureReal_diag_nonbinary_le (x c : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (hc : 2 ≤ c)
    (hF : ∀ m : ℕ, ∑ s ∈ range m, ((s : ℝ) + 2) * x ^ (s + 1) ≤ c - 1) (n D : ℕ) :
    μ.real {ω | 2 ≤ diag (fun j ↦ X j ω) n ∧ ∀ j ≤ n, X j ω ≤ D} ≤
      c ^ (D - 1) * ((∏ t ∈ range (n + 1), ρ t) / x ^ (n + 1)) := by
  have hρ0 : ∀ n, 0 ≤ ρ n := twoSeparatedBound_nonneg μ X ρ hρ
  have hB0 : 0 ≤ (∏ t ∈ range (n + 1), ρ t) / x ^ (n + 1) :=
    div_nonneg (prod_nonneg (fun t _ ↦ hρ0 _)) (pow_pos hx0 _).le
  have hsub : {ω | 2 ≤ diag (fun j ↦ X j ω) n ∧ ∀ j ≤ n, X j ω ≤ D} ⊆
      ⋃ k ∈ range (D - 1), {ω | Tower (fun j ↦ X j ω) D n 0 (D - k)} := by
    rintro ω ⟨h2, hD⟩
    have h2' : 2 ≤ row (fun j ↦ X j ω) n 0 := h2
    have hle : row (fun j ↦ X j ω) n 0 ≤ D :=
      row_le_of_window _ D n 0 (fun l _ hl ↦ hD l (by omega))
    have htow := tower_of_row (fun j ↦ X j ω) D n 0 (fun l _ hl ↦ hD l (by omega))
      (by omega)
    simp only [Set.mem_iUnion, mem_range]
    refine ⟨D - row (fun j ↦ X j ω) n 0, by omega, ?_⟩
    change Tower (fun j ↦ X j ω) D n 0 (D - (D - row (fun j ↦ X j ω) n 0))
    rw [show D - (D - row (fun j ↦ X j ω) n 0) = row (fun j ↦ X j ω) n 0 by omega]
    exact htow
  have hterm : ∀ k ∈ range (D - 1),
      μ.real {ω | Tower (fun j ↦ X j ω) D n 0 (D - k)} ≤
        c ^ k * ((∏ t ∈ range (n + 1), ρ t) / x ^ (n + 1)) := by
    intro k hk
    have hk' := mem_range.mp hk
    have h := measureReal_tower_le μ X hX hindep ρ hρ x c hx0 hx1 (by linarith) hF D n 0
      (D - k) (by omega) (by omega)
    simp only [zero_add] at h
    rwa [show D - (D - k) = k by omega] at h
  have hgeom : (∑ k ∈ range (D - 1), c ^ k) * (c - 1) = c ^ (D - 1) - 1 := geom_sum_mul c _
  have hΓ0 : 0 ≤ ∑ k ∈ range (D - 1), c ^ k :=
    sum_nonneg (fun k _ ↦ pow_nonneg (by linarith) _)
  have hΓ : ∑ k ∈ range (D - 1), c ^ k ≤ c ^ (D - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ c - 1 by linarith) hΓ0]
  calc μ.real {ω | 2 ≤ diag (fun j ↦ X j ω) n ∧ ∀ j ≤ n, X j ω ≤ D}
      ≤ μ.real (⋃ k ∈ range (D - 1), {ω | Tower (fun j ↦ X j ω) D n 0 (D - k)}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ k ∈ range (D - 1), μ.real {ω | Tower (fun j ↦ X j ω) D n 0 (D - k)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ range (D - 1), c ^ k * ((∏ t ∈ range (n + 1), ρ t) / x ^ (n + 1)) :=
        sum_le_sum hterm
    _ = (∑ k ∈ range (D - 1), c ^ k) * ((∏ t ∈ range (n + 1), ρ t) / x ^ (n + 1)) := by
        rw [sum_mul]
    _ ≤ c ^ (D - 1) * ((∏ t ∈ range (n + 1), ρ t) / x ^ (n + 1)) := by
        gcongr

end Reveal

/-- The level generating function at `x = 3/4` is bounded by `15 = 16 - 1`. -/
theorem levelSeries_three_quarters (m : ℕ) :
    ∑ s ∈ range m, ((s : ℝ) + 2) * (3 / 4 : ℝ) ^ (s + 1) ≤ 16 - 1 := by
  have h : ∑ s ∈ range m, ((s : ℝ) + 2) * (3 / 4 : ℝ) ^ (s + 1) =
      15 - (3 / 4 : ℝ) ^ m * (3 * m + 15) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
  rw [h]
  have : 0 ≤ (3 / 4 : ℝ) ^ m * (3 * m + 15) := by positivity
  linarith

/-- The level generating function `∑ (s + 2) x ^ (s + 1)` is bounded by
`(1 - x)⁻² - 1` for every `0 ≤ x < 1`. -/
theorem levelSeries_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ s ∈ range m, ((s : ℝ) + 2) * x ^ (s + 1) ≤ ((1 - x) ^ 2)⁻¹ - 1 := by
  have h : (1 - x) ^ 2 * ∑ s ∈ range m, ((s : ℝ) + 2) * x ^ (s + 1) =
      x * (2 - x) - x ^ m * (x * (2 - x) + m * x * (1 - x)) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [sum_range_succ, mul_add, ih]
        push_cast
        ring
  have hpos : 0 < (1 - x) ^ 2 := pow_pos (by linarith) 2
  have hnn : 0 ≤ x ^ m * (x * (2 - x) + m * x * (1 - x)) := by
    apply mul_nonneg (pow_nonneg hx0 m)
    have h1 : 0 ≤ x * (2 - x) := mul_nonneg hx0 (by linarith)
    have h2 : 0 ≤ (m : ℝ) * x * (1 - x) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hx0) (by linarith)
    linarith
  rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ hpos]
  have hexp : (∑ s ∈ range m, ((s : ℝ) + 2) * x ^ (s + 1) + 1) * (1 - x) ^ 2 =
      (1 - x) ^ 2 * ∑ s ∈ range m, ((s : ℝ) + 2) * x ^ (s + 1) + (1 - x) ^ 2 := by ring
  rw [hexp, h]
  nlinarith

end LeanFormalizations.Gilbreath
