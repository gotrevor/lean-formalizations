/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.SparseSpikeLaw
import LeanFormalizations.Probability.Gilbreath.QuantitativeWordFamilies

/-! # Recurrence of positive-fraction finite families of fair bit words

This module applies the existing disjoint word-family budget theorem only to
the underlying identically distributed bits, never to the spike process.
-/

namespace LeanFormalizations.Gilbreath
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def fairBitNat (n : ℕ) (ω : ℕ → Fin 2) : ℕ := (ω n).val

theorem measurable_fairBitNat (n : ℕ) : Measurable (fairBitNat n) := by
  unfold fairBitNat
  fun_prop

theorem fairBitNat_independent : iIndepFun fairBitNat fairBits :=
  iIndepFun_infinitePi (X := fun _ (b : Fin 2) ↦ b.val)
    (fun _ ↦ measurable_of_countable _)

theorem fairBitNat_identDistrib (n : ℕ) :
    IdentDistrib (fairBitNat n) (fairBitNat 0) fairBits fairBits := by
  have h : IdentDistrib (fun ω : ℕ → Fin 2 ↦ ω n) (fun ω ↦ ω 0)
      fairBits fairBits :=
    ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      simp [fairBits, Measure.infinitePi_map_eval]⟩
  exact h.comp (measurable_of_countable Fin.val)

theorem fairBitNat_atom (b : Fin 2) :
    fairBits.real {ω | fairBitNat 0 ω = b.val} = 1/2 := by
  convert fairBits_coordinate 0 b using 1
  congr 1
  ext ω
  simp [fairBitNat, Fin.ext_iff]

/-- Convert a finite bit vector to a word in the existing trial API. -/
def bitWord {L : ℕ} (b : Fin L → Fin 2) : List ℕ := List.ofFn (fun i ↦ (b i).val)

@[simp] theorem bitWord_length {L : ℕ} (b : Fin L → Fin 2) :
    (bitWord b).length = L := by simp [bitWord]

theorem bitWord_injective (L : ℕ) : Function.Injective (@bitWord L) := by
  intro b c h
  have hfun := List.ofFn_injective h
  funext i
  apply Fin.ext
  exact congrFun hfun i

theorem wordProbability_bitWord (L : ℕ) (b : Fin L → Fin 2) :
    wordProbability fairBits fairBitNat (bitWord b) = (1/2 : ℝ)^L := by
  induction L with
  | zero => simp [bitWord, wordProbability]
  | succ L ih =>
      rw [bitWord, List.ofFn_succ]
      change fairBits.real {ω | fairBitNat 0 ω = (b 0).val} *
        wordProbability fairBits fairBitNat (bitWord (fun i ↦ b i.succ)) = _
      rw [fairBitNat_atom, ih, pow_succ]
      ring

theorem mem_wordMatch_ofFn_iff {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω)
    (n L : ℕ) (b : Fin L → ℕ) :
    ω ∈ wordMatch X n (List.ofFn b) ↔ ∀ i : Fin L, X (n+1+i.val) ω = b i := by
  induction L generalizing n with
  | zero => simp [wordMatch]
  | succ L ih =>
      rw [List.ofFn_succ]
      change (X (n+1) ω = b 0 ∧ ω ∈ wordMatch X (n+1) (List.ofFn (fun i ↦ b i.succ))) ↔ _
      rw [ih]
      constructor
      · rintro ⟨h₀, ht⟩ i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using h₀
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht j
      · intro h
        exact ⟨by simpa using h 0,
          fun i ↦ by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h i.succ⟩

/-- Arbitrarily long disjoint bit blocks realize any prescribed family with
a fixed positive fraction of the bit cube infinitely often. -/
theorem ae_frequently_fairBitWord_family
    (t : ℕ → ℕ) (ht : Monotone t) (L : ℕ → ℕ)
    (W : (k : ℕ) → Finset (Fin (L k) → Fin 2))
    (hgap : ∀ k, t k + L k ≤ t (k+1))
    (c : ℝ) (hc : 0 < c) (hcard : ∀ k, c * (2 : ℝ)^(L k) ≤ (W k).card) :
    ∀ᵐ ω ∂fairBits, ∃ᶠ k in atTop, (fun i : Fin (L k) ↦ ω (t k+1+i.val)) ∈ W k := by
  let V : ℕ → Finset (List ℕ) := fun k ↦ (W k).image bitWord
  have hlen : ∀ k w, w ∈ V k → w.length = L k := by
    intro k w hw
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw
    exact bitWord_length b
  have hcost (k : ℕ) (ω : ℕ → Fin 2) :
      selectedWordCost fairBits fairBitNat (V k) (fun _ ↦ Set.univ) ω =
        (W k).card * (1/2 : ℝ)^(L k) := by
    unfold selectedWordCost V
    rw [Finset.sum_image (fun b _ c _ h ↦ bitWord_injective (L k) h)]
    simp [wordProbability_bitWord]
  have hlower (k : ℕ) (ω : ℕ → Fin 2) :
      c ≤ selectedWordCost fairBits fairBitNat (V k) (fun _ ↦ Set.univ) ω := by
    rw [hcost, one_div, inv_pow]
    exact (le_mul_inv_iff₀ (by positivity : 0 < (2 : ℝ)^(L k))).mpr (hcard k)
  have hbudget (ω : ℕ → Fin 2) :
      ¬Summable (fun k ↦ selectedWordCost fairBits fairBitNat (V k) (fun _ ↦ Set.univ) ω) := by
    intro hs
    have hconst : Summable (fun _ : ℕ ↦ c) := hs.of_nonneg_of_le (fun _ ↦ hc.le)
      (fun k ↦ hlower k ω)
    simpa only [summable_const_iff, hc.ne', not_false_eq_true] using hconst
  filter_upwards [ae_frequently_disjoint_selectedWordMatch_iff fairBits fairBitNat
    measurable_fairBitNat fairBitNat_independent fairBitNat_identDistrib
    t ht L V hlen hgap (fun _ _ ↦ Set.univ) (fun _ _ _ ↦ MeasurableSet.univ)]
    with ω hω
  apply (hω.mpr (hbudget ω)).mono
  intro k hk
  simp only [selectedWordMatch, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ,
    true_and] at hk
  obtain ⟨w, hw, hm⟩ := hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  have he := (mem_wordMatch_ofFn_iff fairBitNat ω (t k) (L k) (fun i ↦ (b i).val)).mp hm
  have hbits : (fun i : Fin (L k) ↦ ω (t k+1+i.val)) = b := by
    funext i
    apply Fin.ext
    exact he i
  rwa [hbits]

end
end LeanFormalizations.Gilbreath
