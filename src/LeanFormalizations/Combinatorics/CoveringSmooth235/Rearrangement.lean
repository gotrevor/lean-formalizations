/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Nested rearrangement (`NOTE.md` Lemma 1 and Lemma 2), discrete form

`NOTE.md` Lemma 1 compares `E Φ(Σ w_j 1_{E_j})` with the "fully nested" configuration
`E Φ(Σ w_j 1{U ≤ u_j})`.  Here the comparison variable is discrete: a law `p` on `{0, …, N}`
(the variable `T`), and each event `E_j` carries a level `k j` with `P(E_j) ≤ P(T ≥ k j)`.
The nested configuration is then `Σ_j w_j 1{k j ≤ T}`.

The function `φ` only needs to be nondecreasing with nondecreasing increments
(`IncrMono`); `t ↦ max (t - δ) 0` is the instance used by the criterion.

The proof is the telescoping argument of `NOTE.md` Lemma 1, organised as an induction that
inserts the indices in order of increasing level (`Finset.induction_on_max_value`).
-/

namespace LeanFormalizations.CoveringSmooth235

open Finset

/-- `φ` is nondecreasing and has nondecreasing increments (a discrete convexity). -/
structure IncrMono (φ : ℚ → ℚ) : Prop where
  mono : Monotone φ
  incr : ∀ z s w : ℚ, z ≤ s → 0 ≤ w → φ (z + w) - φ z ≤ φ (s + w) - φ s

/-- The hinge `t ↦ max (t - δ) 0` is nondecreasing with nondecreasing increments. -/
theorem incrMono_hinge (δ : ℚ) : IncrMono (fun t => max (t - δ) 0) where
  mono := fun a b h => max_le_max (by linarith) le_rfl
  incr := by
    intro z s w hzs hw
    rcases le_total (z - δ) 0 with h1 | h1 <;>
    rcases le_total (z + w - δ) 0 with h2 | h2 <;>
    rcases le_total (s - δ) 0 with h3 | h3 <;>
    rcases le_total (s + w - δ) 0 with h4 | h4 <;>
    simp only [max_eq_right, max_eq_left, h1, h2, h3, h4] <;> linarith

/-- **Lemma 1 (discrete nested rearrangement).**  Let `X` be a finite set (uniform measure),
`E j ⊆ X` events with weights `w j ≥ 0` and levels `k j`, and `p` a law on `{0, …, N}` with
`#(E j) ≤ #X · P(T ≥ k j)`.  Then
`Σ_{x ∈ X} φ(Σ_j w_j 1_{E_j}(x)) ≤ #X · Σ_t p t · φ(Σ_j w_j 1{k j ≤ t})`. -/
theorem lemma1 {α β : Type*} [DecidableEq β] (φ : ℚ → ℚ) (hφ : IncrMono φ)
    (X : Finset α) (ι : Finset β) (E : β → α → Prop) [∀ j x, Decidable (E j x)]
    (w : β → ℚ) (hw : ∀ j ∈ ι, 0 ≤ w j) (k : β → ℕ) (N : ℕ) (p : ℕ → ℚ)
    (hp1 : ∑ t ∈ range (N + 1), p t = 1)
    (hE : ∀ j ∈ ι, ((X.filter (E j)).card : ℚ) ≤
      X.card * ∑ t ∈ (range (N + 1)).filter (fun t => k j ≤ t), p t) :
    ∑ x ∈ X, φ (∑ j ∈ ι, if E j x then w j else 0) ≤
      X.card * ∑ t ∈ range (N + 1), p t * φ (∑ j ∈ ι, if k j ≤ t then w j else 0) := by
  induction ι using Finset.induction_on_max_value k with
  | empty =>
    simp [← sum_mul, hp1]
  | insert a s ha hmax ih =>
    have hw' : ∀ j ∈ s, 0 ≤ w j := fun j hj => hw j (mem_insert_of_mem hj)
    have hE' := fun j hj => hE j (mem_insert_of_mem hj)
    specialize ih hw' hE'
    have hwa : 0 ≤ w a := hw a (mem_insert_self a s)
    set σ := ∑ j ∈ s, w j with hσ
    set Δ := φ (σ + w a) - φ σ with hΔ
    have hΔ0 : 0 ≤ Δ := by
      have := hφ.mono (show σ ≤ σ + w a by linarith); simp only [hΔ]; linarith
    -- left side: each new term costs at most `1_{E a} · Δ`
    have hL : ∀ x ∈ X, φ (∑ j ∈ insert a s, if E j x then w j else 0) ≤
        φ (∑ j ∈ s, if E j x then w j else 0) + (if E a x then Δ else 0) := by
      intro x _
      rw [sum_insert ha]
      have hZ : (∑ j ∈ s, if E j x then w j else 0) ≤ σ :=
        sum_le_sum fun j hj => by split_ifs <;> [exact le_rfl; exact hw' j hj]
      split_ifs with hx
      · have := hφ.incr _ _ _ hZ hwa
        rw [add_comm (w a)]; linarith
      · simp
    have hLsum : ∑ x ∈ X, φ (∑ j ∈ insert a s, if E j x then w j else 0) ≤
        ∑ x ∈ X, φ (∑ j ∈ s, if E j x then w j else 0) + (X.filter (E a)).card * Δ := by
      calc _ ≤ ∑ x ∈ X, (φ (∑ j ∈ s, if E j x then w j else 0) + (if E a x then Δ else 0)) :=
            sum_le_sum hL
        _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    -- right side: the new index only changes the atoms `t ≥ k a`, where the old sum is `σ`
    have hR : ∑ t ∈ range (N + 1), p t * φ (∑ j ∈ insert a s, if k j ≤ t then w j else 0) =
        ∑ t ∈ range (N + 1), p t * φ (∑ j ∈ s, if k j ≤ t then w j else 0) +
          (∑ t ∈ (range (N + 1)).filter (fun t => k a ≤ t), p t) * Δ := by
      rw [sum_filter, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_insert ha]
      split_ifs with ht
      · have : (∑ j ∈ s, if k j ≤ t then w j else 0) = σ :=
          sum_congr rfl fun j hj => by simp [(hmax j hj).trans ht]
        rw [this, add_comm (w a)]; simp only [hΔ]; ring
      · simp
    have hEa := hE a (mem_insert_self a s)
    rw [hR, mul_add]
    have := mul_le_mul_of_nonneg_right hEa hΔ0
    nlinarith [this]

/-- **Lemma 2 (two-coordinate nested comparison).**  Boxes `B j × C j ⊆ X₂ × X₃` with weights
`w j ≥ 0`; the sides satisfy `#(B j) ≤ #X₂ · P(T₂ ≥ a j)` and `#(C j) ≤ #X₃ · P(T₃ ≥ b j)` for
laws `p₂`, `p₃`.  Then the uniform average of `φ(Σ_j w_j 1_{B_j × C_j})` is at most
`E φ(Σ_j w_j 1{a j ≤ T₂, b j ≤ T₃})` with `T₂`, `T₃` independent.  (Condition on `x₂`, apply
`lemma1` in `x₃`, then apply it again in `x₂` for each value of `T₃`.) -/
theorem lemma2 {α₂ α₃ β : Type*} [DecidableEq β] (φ : ℚ → ℚ) (hφ : IncrMono φ)
    (X₂ : Finset α₂) (X₃ : Finset α₃) (ι : Finset β)
    (B : β → α₂ → Prop) [∀ j x, Decidable (B j x)] (C : β → α₃ → Prop) [∀ j x, Decidable (C j x)]
    (w : β → ℚ) (hw : ∀ j ∈ ι, 0 ≤ w j) (a b : β → ℕ) (N₂ N₃ : ℕ) (p₂ p₃ : ℕ → ℚ)
    (hp₂1 : ∑ t ∈ range (N₂ + 1), p₂ t = 1) (hp₃1 : ∑ t ∈ range (N₃ + 1), p₃ t = 1)
    (hp₃ : ∀ t, 0 ≤ p₃ t)
    (hB : ∀ j ∈ ι, ((X₂.filter (B j)).card : ℚ) ≤
      X₂.card * ∑ t ∈ (range (N₂ + 1)).filter (fun t => a j ≤ t), p₂ t)
    (hC : ∀ j ∈ ι, ((X₃.filter (C j)).card : ℚ) ≤
      X₃.card * ∑ t ∈ (range (N₃ + 1)).filter (fun t => b j ≤ t), p₃ t) :
    ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, φ (∑ j ∈ ι, if B j x₂ ∧ C j x₃ then w j else 0) ≤
      X₂.card * X₃.card * ∑ t₂ ∈ range (N₂ + 1), ∑ t₃ ∈ range (N₃ + 1),
        p₂ t₂ * p₃ t₃ * φ (∑ j ∈ ι, if a j ≤ t₂ ∧ b j ≤ t₃ then w j else 0) := by
  -- step 1: for each `x₂`, rearrange in `x₃`
  have h1 : ∀ x₂ ∈ X₂, ∑ x₃ ∈ X₃, φ (∑ j ∈ ι, if B j x₂ ∧ C j x₃ then w j else 0) ≤
      X₃.card * ∑ t₃ ∈ range (N₃ + 1),
        p₃ t₃ * φ (∑ j ∈ ι, if B j x₂ then (if b j ≤ t₃ then w j else 0) else 0) := by
    intro x₂ _
    have := lemma1 φ hφ X₃ ι C (fun j => if B j x₂ then w j else 0)
      (fun j hj => by split_ifs <;> [exact hw j hj; exact le_rfl]) b N₃ p₃ hp₃1 hC
    convert this using 4 with x₃ _ j _ t₃ _
    · by_cases h1 : B j x₂ <;> by_cases h2 : C j x₃ <;> simp [h1, h2]
    · congr 1; refine sum_congr rfl fun j _ => ?_
      by_cases h1 : B j x₂ <;> by_cases h2 : b j ≤ t₃ <;> simp [h1, h2]
  -- step 2: for each `t₃`, rearrange in `x₂`
  have h2 : ∀ t₃ ∈ range (N₃ + 1), ∑ x₂ ∈ X₂,
      φ (∑ j ∈ ι, if B j x₂ then (if b j ≤ t₃ then w j else 0) else 0) ≤
      X₂.card * ∑ t₂ ∈ range (N₂ + 1),
        p₂ t₂ * φ (∑ j ∈ ι, if a j ≤ t₂ ∧ b j ≤ t₃ then w j else 0) := by
    intro t₃ _
    have := lemma1 φ hφ X₂ ι B (fun j => if b j ≤ t₃ then w j else 0)
      (fun j hj => by split_ifs <;> [exact hw j hj; exact le_rfl]) a N₂ p₂ hp₂1 hB
    convert this using 4 with t₂ _
    congr 1; refine sum_congr rfl fun j _ => ?_
    by_cases h1 : a j ≤ t₂ <;> by_cases h2 : b j ≤ t₃ <;> simp [h1, h2]
  calc _ ≤ ∑ x₂ ∈ X₂, X₃.card * ∑ t₃ ∈ range (N₃ + 1),
        p₃ t₃ * φ (∑ j ∈ ι, if B j x₂ then (if b j ≤ t₃ then w j else 0) else 0) :=
        sum_le_sum h1
    _ = X₃.card * ∑ t₃ ∈ range (N₃ + 1), p₃ t₃ * ∑ x₂ ∈ X₂,
        φ (∑ j ∈ ι, if B j x₂ then (if b j ≤ t₃ then w j else 0) else 0) := by
        rw [← mul_sum, sum_comm]; simp_rw [mul_sum]
    _ ≤ X₃.card * ∑ t₃ ∈ range (N₃ + 1), p₃ t₃ * (X₂.card * ∑ t₂ ∈ range (N₂ + 1),
        p₂ t₂ * φ (∑ j ∈ ι, if a j ≤ t₂ ∧ b j ≤ t₃ then w j else 0)) := by
        gcongr with t₃ ht₃
        · exact hp₃ t₃
        · exact h2 t₃ ht₃
    _ = _ := by
        rw [sum_comm]; simp_rw [mul_sum]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring

end LeanFormalizations.CoveringSmooth235
