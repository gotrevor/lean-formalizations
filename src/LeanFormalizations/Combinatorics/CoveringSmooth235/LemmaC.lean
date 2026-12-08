/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Certificate

/-!
# Lemma C: no one-parity design (`NOTE.md` §4.4, `ROUND2.md` §1)

Suppose every class of `S` whose modulus is `2^a 3^b` with `a ≥ 1` lies in one residue class
`e mod 2`.  Work on `range 2^A × range 3^B` (depths as in the criterion).

* `H₀ ⊆ range 2^A`: the points `≢ e (mod 2)`, `|H₀| ≥ 2^A / 2`.
* `X₃ ⊆ range 3^B`: the points outside the pure `3`-power classes (moduli `9, 27, …`), of size
  `y ≥ 3^B (1 − π₃)` with `π₃ ≤ Σ_{b = 2}^{B} 3^-b < 1/6`.

Over `H₀ × X₃` no class with `c = 0` applies (even-modulus classes have parity `e`, pure
`3`-powers miss `X₃`), so `fibre_kraft` gives Kraft sum `≥ 1` at each point.  Summing:

`|H₀| y ≤ Σ_{p, c ≥ 1} 5^-c |H₀ ∩ ball₂ p| |X₃ ∩ ball₃ p| ≤ |H₀| Σ_{shapes ≠ (0,0,1)} u(a) V(b) w(c)`

with `u(0) = 1`, `u(a) = 2·2^-a`, `V(0) = y`, `V(b) = 3^B 3^-b`, `w(c) = 5^-c` (`c ≥ 1`).  The shape
sum is `(Σu)(ΣV)(Σw) − y/5 ≤ 3 (y + 3^B/2)/4 − y/5`, hence `y ≤ (5/6) 3^B`, contradicting
`π₃ < 1/6`.  This is the hand count `(1 − t)/2 < (11/40)(1 − t) + 3/16` of the note, scaled.
-/

namespace LeanFormalizations.CoveringSmooth235

open Finset

theorem shape_injOn (S : CongruenceSystem) (hinj : Set.InjOn Prod.snd (S : Set (ℤ × ℕ)))
    (hsm : ∀ p ∈ S, IsSmooth235 p.2) : Set.InjOn shape (S : Set (ℤ × ℕ)) := by
  intro p hp p' hp' h
  apply hinj hp hp'
  simp only [shape, Prod.mk.injEq] at h
  rw [smooth_eq (hsm p hp), smooth_eq (hsm p' hp'), h.1, h.2.1, h.2.2]

/-- A nonnegative shape function summed over a distinct smooth system is at most its sum over
any set of shapes containing the shapes of the system. -/
theorem sum_shape_le_of_subset (S : CongruenceSystem)
    (hinj : Set.InjOn Prod.snd (S : Set (ℤ × ℕ))) (hsm : ∀ p ∈ S, IsSmooth235 p.2)
    (T : Finset Shape) (hT : ∀ p ∈ S, shape p ∈ T) (g : Shape → ℚ) (hg : ∀ s, 0 ≤ g s) :
    ∑ p ∈ S, g (shape p) ≤ ∑ s ∈ T, g s := by
  rw [← sum_image (f := g) (shape_injOn S hinj hsm)]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun _ _ _ => hg _)
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
  exact hT p hp

theorem sum_shapeBox_mul (A B C : ℕ) (u v w : ℕ → ℚ) :
    ∑ s ∈ shapeBox A B C, u s.1 * v s.2.1 * w s.2.2 =
      (∑ a ∈ range (A + 1), u a) * (∑ b ∈ range (B + 1), v b) * (∑ c ∈ range (C + 1), w c) := by
  rw [shapeBox, sum_product, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]

/-- Uncapped geometric sum from `lo`. -/
theorem geo_le (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (lo n : ℕ) :
    ∑ e ∈ range (n + 1), (if lo ≤ e then (1 / (ℓ : ℚ)) ^ e else 0) ≤
      (1 / (ℓ : ℚ)) ^ lo * ℓ / (ℓ - 1) := by
  have := geo_sum_le ℓ hℓ none lo n
  simpa [capOK, geo] using this

theorem e2_two : e2 2 = 1 := by
  simp [e2, Nat.Prime.factorization_self Nat.prime_two]

/-- **Lemma C.**  In a distinct covering with all moduli `2^a 3^b 5^c ≥ 9`, the classes with
modulus `2^a 3^b`, `a ≥ 1`, do not all lie in one residue class mod `2`. -/
theorem lemmaC (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) (e : ℤ)
    (hpar : ∀ p ∈ S, (∃ a b : ℕ, 1 ≤ a ∧ p.2 = 2 ^ a * 3 ^ b) → p.1 ≡ e [ZMOD 2]) : False := by
  obtain ⟨⟨hcov, hinj, -⟩, hK⟩ := hS
  have hsm : ∀ p ∈ S, IsSmooth235 p.2 := fun p hp => (hK p hp).2
  have h9 : ∀ p ∈ S, 9 ≤ p.2 := fun p hp => (hK p hp).1
  set A := max 4 (S.sup fun p => e2 p.2)
  set B := max 4 (S.sup fun p => e3 p.2)
  set C := max 4 (S.sup fun p => e5 p.2)
  have hA4 : 4 ≤ A := le_max_left _ _
  have hC4 : 4 ≤ C := le_max_left _ _
  have hA : ∀ p ∈ S, e2 p.2 ≤ A := fun p hp =>
    le_trans (le_sup (f := fun p => e2 p.2) hp) (le_max_right _ _)
  have hB : ∀ p ∈ S, e3 p.2 ≤ B := fun p hp =>
    le_trans (le_sup (f := fun p => e3 p.2) hp) (le_max_right _ _)
  have hC : ∀ p ∈ S, e5 p.2 ≤ C := fun p hp =>
    le_trans (le_sup (f := fun p => e5 p.2) hp) (le_max_right _ _)
  -- the wrong-parity half `H₀`
  set H₀ := (range (2 ^ A)).filter (fun x : ℕ => ¬ (x : ℤ) ≡ e [ZMOD 2]) with hH₀
  have hH₀c : ((2 : ℕ) : ℚ) ^ A * (1 - 1 / 2) ≤ H₀.card := by
    have h1 := card_filter_add_card_filter_not (s := range (2 ^ A))
      (fun x : ℕ => (x : ℤ) ≡ e [ZMOD 2])
    have h2 : ((range (2 ^ A)).filter (fun x : ℕ => (x : ℤ) ≡ e [ZMOD 2])).card ≤ 2 ^ (A - 1) := by
      have := card_filter_modEq_le 2 (2 ^ (A - 1)) (by norm_num) e
      rwa [← pow_succ', Nat.sub_add_cancel (by omega)] at this
    rw [card_range] at h1
    have h1' : ((range (2 ^ A)).filter (fun x : ℕ => (x : ℤ) ≡ e [ZMOD 2])).card + H₀.card = 2 ^ A :=
      h1
    have h3 : 2 ^ A = 2 * 2 ^ (A - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h4 : 2 ^ (A - 1) ≤ H₀.card := by clear_value H₀; omega
    have h5 : ((2 : ℕ) : ℚ) ^ A = 2 * (2 : ℚ) ^ (A - 1) := by exact_mod_cast h3
    have h6 : ((2 : ℚ) ^ (A - 1)) ≤ H₀.card := by exact_mod_cast h4
    rw [h5]; linarith
  -- the complement `X₃` of the pure `3`-power classes
  set P₃ := S.filter (fun p => e2 p.2 = 0 ∧ e5 p.2 = 0) with hP₃
  set π₃ : ℚ := ∑ p ∈ P₃, (1 / (3 : ℕ) : ℚ) ^ e3 p.2 with hπ₃
  set X₃ := (range (3 ^ B)).filter (fun x => ∀ p ∈ P₃, ¬ inBall 3 e3 p x) with hX₃
  have hX₃c : ((3 : ℕ) : ℚ) ^ B * (1 - π₃) ≤ X₃.card :=
    card_compl_balls 3 (by norm_num) e3 B P₃ (fun p hp => hB p (mem_filter.1 hp).1) π₃ le_rfl
  -- `π₃ < 1/6`
  have hπ₃lt : π₃ < 1 / 6 := by
    have hinj3 : Set.InjOn (fun p : ℤ × ℕ => e3 p.2) (P₃ : Set (ℤ × ℕ)) := by
      intro p hp p' hp' h
      have hp := mem_filter.1 hp
      have hp' := mem_filter.1 hp'
      apply hinj hp.1 hp'.1
      rw [smooth_eq (hsm p hp.1), smooth_eq (hsm p' hp'.1), hp.2.1, hp.2.2, hp'.2.1, hp'.2.2]
      simp only at h; rw [h]
    have h1 : π₃ = ∑ b ∈ P₃.image (fun p => e3 p.2), (1 / (3 : ℕ) : ℚ) ^ b := by
      rw [sum_image hinj3]
    have hsub : P₃.image (fun p => e3 p.2) ⊆
        (range (B + 1)).filter (fun b => capOK (some B) b = true ∧ 2 ≤ b) := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
      have hp := mem_filter.1 hp
      refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hB p hp.1)), ?_, ?_⟩
      · simp [capOK, hB p hp.1]
      · by_contra hlt
        have hm := smooth_eq (hsm p hp.1)
        rw [hp.2.1, hp.2.2] at hm
        have h9p := h9 p hp.1
        interval_cases h : e3 p.2 <;> simp_all
    have h2 : π₃ ≤ geo 3 (some B) 2 := by
      rw [h1]
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
      rw [sum_filter]
      exact geo_sum_le 3 (by norm_num) (some B) 2 B
    refine lt_of_le_of_lt h2 ?_
    simp only [geo]
    split_ifs
    · norm_num
    · have : (0 : ℚ) < (1 / ((3 : ℕ) : ℚ)) ^ (B + 1) := by positivity
      push_cast at this ⊢
      nlinarith
  -- Kraft over `H₀ × X₃`
  set S₁ := S.filter (fun p => 1 ≤ e5 p.2) with hS₁
  have hpt : ∀ x₂ ∈ H₀, ∀ x₃ ∈ X₃, (1 : ℚ) ≤ ∑ p ∈ S₁,
      if in2 p x₂ ∧ in3 p x₃ then (1 / 5 : ℚ) ^ e5 p.2 else 0 := by
    intro x₂ hx₂ x₃ hx₃
    refine fibre_kraft S hcov hsm A B C hA hB hC x₂ x₃ fun p hp h5 hpx => ?_
    by_cases h2 : e2 p.2 = 0
    · exact (mem_filter.1 hx₃).2 p (mem_filter.2 ⟨hp, h2, h5⟩) hpx.2
    · have hm := smooth_eq (hsm p hp)
      rw [h5, pow_zero, mul_one] at hm
      have hpe := hpar p hp ⟨e2 p.2, e3 p.2, by omega, hm⟩
      have hx := hpx.1
      simp only [in2, inBall] at hx
      have hx2 : (x₂ : ℤ) ≡ p.1 [ZMOD 2] :=
        Int.ModEq.of_dvd (dvd_pow_self _ h2) (by exact_mod_cast hx)
      exact (mem_filter.1 hx₂).2 (hx2.trans hpe)
  -- ball bounds
  set h : ℚ := (H₀.card : ℚ) with hh
  set y : ℚ := (X₃.card : ℚ) with hy
  set N : ℚ := (3 : ℚ) ^ B with hN
  set u : ℕ → ℚ := fun a => (if a = 0 then 1 else 0) + 2 * (if 1 ≤ a then (1 / (2 : ℕ) : ℚ) ^ a else 0)
    with hu
  set V : ℕ → ℚ := fun b => (if b = 0 then y else 0) + N * (if 1 ≤ b then (1 / (3 : ℕ) : ℚ) ^ b else 0)
    with hV
  set w : ℕ → ℚ := fun c => if 1 ≤ c then (1 / (5 : ℕ) : ℚ) ^ c else 0 with hw
  have h2A : (2 : ℚ) ^ A ≤ 2 * h := by push_cast at hH₀c; linarith
  have hb2 : ∀ p ∈ S, ((H₀.filter (in2 p)).card : ℚ) ≤ h * u (e2 p.2) := by
    intro p hp
    by_cases ha : e2 p.2 = 0
    · simp only [hu, ha, ite_true, (by norm_num : ¬ (1 ≤ 0)), ite_false]
      simp only [mul_zero, add_zero, mul_one]
      rw [hh]; exact_mod_cast card_filter_le _ _
    · have h1 : ((H₀.filter (in2 p)).card : ℚ) ≤ ((2 : ℕ) : ℚ) ^ A * (1 / (2 : ℕ)) ^ e2 p.2 :=
        le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (card_ball_le 2 (by norm_num) e2 A p (hA p hp))
      simp only [hu, ha, ite_false, (by omega : 1 ≤ e2 p.2), ite_true, zero_add]
      push_cast at h1 ⊢
      have : (0 : ℚ) ≤ (1 / 2) ^ e2 p.2 := by positivity
      nlinarith
  have hb3 : ∀ p ∈ S, ((X₃.filter (in3 p)).card : ℚ) ≤ V (e3 p.2) := by
    intro p hp
    by_cases hb : e3 p.2 = 0
    · simp only [hV, hb, ite_true, (by norm_num : ¬ (1 ≤ 0)), ite_false, mul_zero, add_zero]
      rw [hy]; exact_mod_cast card_filter_le _ _
    · have h1 : ((X₃.filter (in3 p)).card : ℚ) ≤ ((3 : ℕ) : ℚ) ^ B * (1 / (3 : ℕ)) ^ e3 p.2 :=
        le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (card_ball_le 3 (by norm_num) e3 B p (hB p hp))
      simp only [hV, hb, ite_false, (by omega : 1 ≤ e3 p.2), ite_true, zero_add]
      push_cast at h1 ⊢
      exact h1
  have hy0 : 0 ≤ y := by positivity
  have hN0 : 0 < N := by positivity
  have hu0 : ∀ a, 0 ≤ u a := fun a => by simp only [hu]; split_ifs <;> positivity
  have hV0 : ∀ b, 0 ≤ V b := fun b => by simp only [hV]; split_ifs <;> positivity
  have hw0 : ∀ c, 0 ≤ w c := fun c => by simp only [hw]; split_ifs <;> positivity
  -- the double count
  have hsum : h * y ≤ h * ∑ p ∈ S, u (shape p).1 * V (shape p).2.1 * w (shape p).2.2 := by
    have heq : ∑ x₂ ∈ H₀, ∑ x₃ ∈ X₃, (∑ p ∈ S₁,
        if in2 p x₂ ∧ in3 p x₃ then (1 / 5 : ℚ) ^ e5 p.2 else 0) =
        ∑ p ∈ S₁, (1 / 5 : ℚ) ^ e5 p.2 *
          (((H₀.filter (in2 p)).card : ℚ) * ((X₃.filter (in3 p)).card : ℚ)) := by
      rw [sum_congr rfl fun x₂ _ => sum_comm, sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_boole, ← sum_boole, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun x₂ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x₃ _ => ?_
      by_cases h1 : in2 p x₂ <;> by_cases h2 : in3 p x₃ <;> simp [h1, h2]
    have hle : h * y ≤ ∑ p ∈ S₁, (1 / 5 : ℚ) ^ e5 p.2 *
          (((H₀.filter (in2 p)).card : ℚ) * ((X₃.filter (in3 p)).card : ℚ)) := by
      rw [← heq]
      calc h * y = ∑ x₂ ∈ H₀, ∑ x₃ ∈ X₃, (1 : ℚ) := by simp [hh, hy]
        _ ≤ _ := sum_le_sum fun x₂ hx₂ => sum_le_sum fun x₃ hx₃ => hpt x₂ hx₂ x₃ hx₃
    refine hle.trans ?_
    rw [mul_sum, hS₁, sum_filter]
    refine sum_le_sum fun p hp => ?_
    simp only [shape, hw]
    split_ifs with hc
    · have h1 := hb2 p hp
      have h2 := hb3 p hp
      have hc0 : (0 : ℚ) ≤ (1 / 5) ^ e5 p.2 := by positivity
      have hk0 : (0 : ℚ) ≤ ((X₃.filter (in3 p)).card : ℚ) := by positivity
      calc (1 / 5 : ℚ) ^ e5 p.2 * (((H₀.filter (in2 p)).card : ℚ) * ((X₃.filter (in3 p)).card : ℚ))
          ≤ (1 / 5 : ℚ) ^ e5 p.2 * ((h * u (e2 p.2)) * V (e3 p.2)) := by
            apply mul_le_mul_of_nonneg_left _ hc0
            exact mul_le_mul h1 h2 hk0 (by positivity)
        _ = h * (u (e2 p.2) * V (e3 p.2) * (1 / ((5 : ℕ) : ℚ)) ^ e5 p.2) := by push_cast; ring
    · simp
  -- the shape sum
  have hshape : ∑ p ∈ S, u (shape p).1 * V (shape p).2.1 * w (shape p).2.2 ≤
      3 * (y + N / 2) * (1 / 4) - y / 5 := by
    have hmem : ((0, 0, 1) : Shape) ∈ shapeBox A B C := by
      simp only [shapeBox, mem_product, mem_range]; omega
    have h1 := sum_shape_le_of_subset S hinj hsm ((shapeBox A B C).erase (0, 0, 1))
      (fun p hp => by
        refine mem_erase.2 ⟨fun hs => ?_, ?_⟩
        · simp only [shape, Prod.mk.injEq] at hs
          have hm := smooth_eq (hsm p hp)
          rw [hs.1, hs.2.1, hs.2.2] at hm
          have := h9 p hp
          omega
        · simp only [shapeBox, shape, mem_product, mem_range]
          exact ⟨Nat.lt_succ_of_le (hA p hp), Nat.lt_succ_of_le (hB p hp),
            Nat.lt_succ_of_le (hC p hp)⟩)
      (fun s => u s.1 * V s.2.1 * w s.2.2) (fun s => by
        have := hu0 s.1; have := hV0 s.2.1; have := hw0 s.2.2; positivity)
    rw [sum_erase_eq_sub hmem, sum_shapeBox_mul] at h1
    refine h1.trans ?_
    have hU : ∑ a ∈ range (A + 1), u a ≤ 3 := by
      simp only [hu, sum_add_distrib, ← mul_sum]
      rw [sum_ite_eq' (range (A + 1)) 0 (fun _ => (1 : ℚ))]
      simp only [mem_range, Nat.succ_pos, ite_true]
      have := geo_le 2 le_rfl 1 A
      norm_num at this ⊢
      linarith
    have hVs : ∑ b ∈ range (B + 1), V b ≤ y + N / 2 := by
      simp only [hV, sum_add_distrib, ← mul_sum]
      rw [sum_ite_eq' (range (B + 1)) 0 (fun _ => y)]
      simp only [mem_range, Nat.succ_pos, ite_true]
      have := geo_le 3 (by norm_num) 1 B
      norm_num at this ⊢
      nlinarith
    have hWs : ∑ c ∈ range (C + 1), w c ≤ 1 / 4 := by
      have := geo_le 5 (by norm_num) 1 C
      simp only [hw]
      norm_num at this ⊢
      linarith
    have hU0 : 0 ≤ ∑ a ∈ range (A + 1), u a := sum_nonneg fun a _ => hu0 a
    have hVs0 : 0 ≤ ∑ b ∈ range (B + 1), V b := sum_nonneg fun b _ => hV0 b
    have hW0 : 0 ≤ ∑ c ∈ range (C + 1), w c := sum_nonneg fun c _ => hw0 c
    have hg : u (0, 0, 1).1 * V (0, 0, 1).2.1 * w (0, 0, 1).2.2 = y / 5 := by
      simp only [hu, hV, hw]; norm_num; ring
    rw [hg]
    have := mul_le_mul (mul_le_mul hU hVs hVs0 (by norm_num)) hWs hW0 (by positivity)
    linarith
  -- conclude
  have hh0 : 0 < h := by
    have : (0 : ℚ) < (2 : ℚ) ^ A := by positivity
    push_cast at hH₀c; linarith
  have hyle : y ≤ 5 / 6 * N := by
    have := le_of_mul_le_mul_left (hsum.trans (mul_le_mul_of_nonneg_left hshape hh0.le)) hh0
    linarith
  have hyge : N * (1 - π₃) ≤ y := by push_cast at hX₃c; exact hX₃c
  have : N * π₃ < N * (1 / 6) := mul_lt_mul_of_pos_left hπ₃lt hN0
  linarith

end LeanFormalizations.CoveringSmooth235
