/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Basic
import LeanFormalizations.Combinatorics.CoveringSmooth235.Rearrangement

/-!
# The criterion (`NOTE.md` Proposition 3), finite form

For a finite covering `S` with `5`-smooth moduli, take depths `A', B', C'` at least the
exponents of every modulus and work on `range 2^A' × range 3^B' × range 5^C'`.  A congruence of
shape `(a, b, c)` is a box there, and (Chinese remainder theorem) a covering of `ℤ` covers every
point of the box product.

* `X₂ ⊆ range 2^A'`, `X₃ ⊆ range 3^B'`: the points outside the pure `2`-power (resp.
  `3`-power) classes, of density `≥ 1 − π₂` (resp. `1 − π₃`).
* Over a point `(x₂, x₃) ∈ X₂ × X₃` either a mixed class (`a, b ≥ 1`, `c = 0`) contains it,
  or the `5`-fibre is covered by the classes with `c ≥ 1`, which forces the Kraft sum
  `F(x₂, x₃) = Σ 5^-c ≥ 1`.
* Union bound on the first alternative, convex Markov with `φ = (· − δ)₊` and `lemma2` on
  the second.

The output `core_criterion` is the inequality `1 ≤ L_mix + E φ(G_S)/(1 − δ)`; a numerical
certificate that the right side is `< 1` then refutes the covering.
-/

namespace LeanFormalizations.CoveringSmooth235

open Finset

/-! ## Exponents of a smooth modulus -/

/-- The exponent of `2` in `m`. -/
def e2 (m : ℕ) : ℕ := m.factorization 2
/-- The exponent of `3` in `m`. -/
def e3 (m : ℕ) : ℕ := m.factorization 3
/-- The exponent of `5` in `m`. -/
def e5 (m : ℕ) : ℕ := m.factorization 5

theorem factorization_smooth (a b c : ℕ) :
    e2 (2 ^ a * 3 ^ b * 5 ^ c) = a ∧ e3 (2 ^ a * 3 ^ b * 5 ^ c) = b ∧
      e5 (2 ^ a * 3 ^ b * 5 ^ c) = c := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have h3 : Nat.Prime 3 := Nat.prime_three
  have h5 : Nat.Prime 5 := Nat.prime_five
  simp only [e2, e3, e5]
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [h2.factorization_pow, h3.factorization_pow, h5.factorization_pow, Finsupp.single_apply]

theorem smooth_eq {m : ℕ} (h : IsSmooth235 m) : m = 2 ^ e2 m * 3 ^ e3 m * 5 ^ e5 m := by
  obtain ⟨a, b, c, rfl⟩ := h
  obtain ⟨ha, hb, hc⟩ := factorization_smooth a b c
  rw [ha, hb, hc]

/-! ## The comparison law: `P(T ≥ e) = η ℓ^-e` for `e ≥ 1`, lumped at the depth `N` -/

/-- Tail probability `P(T ≥ e)`: `1` at `e = 0`, `η / ℓ^e` for `e ≥ 1`. -/
def tailQ (η : ℚ) (ℓ e : ℕ) : ℚ := if e = 0 then 1 else η / (ℓ : ℚ) ^ e

/-- The law of `min (T, N)`. -/
def lawQ (η : ℚ) (ℓ N t : ℕ) : ℚ :=
  if t < N then tailQ η ℓ t - tailQ η ℓ (t + 1) else tailQ η ℓ t

theorem sum_Ico_telescope (q : ℕ → ℚ) {a n : ℕ} (h : a ≤ n) :
    ∑ t ∈ Ico a n, (q t - q (t + 1)) = q a - q n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; ring

theorem sum_lawQ_ge (η : ℚ) (ℓ N a : ℕ) (ha : a ≤ N) :
    ∑ t ∈ (range (N + 1)).filter (fun t => a ≤ t), lawQ η ℓ N t = tailQ η ℓ a := by
  have hset : (range (N + 1)).filter (fun t => a ≤ t) = insert N (Ico a N) := by
    ext t; simp only [mem_filter, mem_range, mem_insert, mem_Ico]; omega
  rw [hset, sum_insert (by simp), lawQ, if_neg (lt_irrefl N)]
  rw [sum_congr rfl (g := fun t => tailQ η ℓ t - tailQ η ℓ (t + 1)) (fun t ht => by
    rw [lawQ, if_pos (mem_Ico.1 ht).2]), sum_Ico_telescope _ ha]
  ring

theorem sum_lawQ (η : ℚ) (ℓ N : ℕ) : ∑ t ∈ range (N + 1), lawQ η ℓ N t = 1 := by
  have := sum_lawQ_ge η ℓ N 0 (Nat.zero_le _)
  simp only [Nat.zero_le, filter_true_of_mem, implies_true] at this
  rw [this]; simp [tailQ]

theorem tailQ_nonneg {η : ℚ} (hη : 0 ≤ η) (ℓ e : ℕ) : 0 ≤ tailQ η ℓ e := by
  unfold tailQ; split_ifs <;> positivity

theorem tailQ_succ_le {η : ℚ} (hη : 0 ≤ η) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hηℓ : η ≤ ℓ) (e : ℕ) :
    tailQ η ℓ (e + 1) ≤ tailQ η ℓ e := by
  have hℓ' : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  unfold tailQ
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [zero_add, one_ne_zero, if_false, pow_one, if_true]
    rw [div_le_one (by linarith)]; exact hηℓ
  · rw [if_neg (by omega), if_neg (by omega)]
    apply div_le_div_of_nonneg_left hη (by positivity)
    rw [pow_succ]; nlinarith [one_le_pow₀ (n := e) hℓ']

theorem lawQ_nonneg {η : ℚ} (hη : 0 ≤ η) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hηℓ : η ≤ ℓ) (N t : ℕ) :
    0 ≤ lawQ η ℓ N t := by
  unfold lawQ; split_ifs
  · linarith [tailQ_succ_le hη hℓ hηℓ t]
  · exact tailQ_nonneg hη ℓ t

/-! ## Counting a residue class in an initial segment -/

theorem card_filter_modEq_le (d e : ℕ) (hd : 0 < d) (r : ℤ) :
    ((range (d * e)).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD d])).card ≤ e := by
  calc _ ≤ (range e).card := by
        apply card_le_card_of_injOn (fun x => x / d)
        · intro x hx
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx
          simp only [coe_range, Set.mem_Iio]
          exact Nat.div_lt_of_lt_mul hx.1
        · intro x hx y hy hxy
          simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
          have hm : x % d = y % d := by
            have := hx.2.trans hy.2.symm
            exact (Int.natCast_modEq_iff).1 this
          simp only at hxy
          rw [← Nat.div_add_mod x d, ← Nat.div_add_mod y d, hxy, hm]
    _ = e := card_range e

theorem card_filter_ball_le (ℓ A a : ℕ) (hℓ : 0 < ℓ) (ha : a ≤ A) (r : ℤ) :
    ((range (ℓ ^ A)).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD ((ℓ : ℤ) ^ a)])).card ≤
      ℓ ^ (A - a) := by
  have := card_filter_modEq_le (ℓ ^ a) (ℓ ^ (A - a)) (by positivity) r
  rw [← pow_add, Nat.add_sub_cancel' ha] at this
  simpa using this

/-! ## The reduction -/

/-- `x` lies in the `ℓ`-side (a ball of radius `ℓ^-e`) of the class `p`. -/
def inBall (ℓ : ℕ) (e : ℕ → ℕ) (p : ℤ × ℕ) (x : ℕ) : Prop :=
  (x : ℤ) ≡ p.1 [ZMOD (ℓ : ℤ) ^ e p.2]

/-- `x` lies in the `2`-side of the class `p`. -/
abbrev in2 (p : ℤ × ℕ) (x : ℕ) : Prop := inBall 2 e2 p x
/-- `x` lies in the `3`-side of the class `p`. -/
abbrev in3 (p : ℤ × ℕ) (x : ℕ) : Prop := inBall 3 e3 p x
/-- `x` lies in the `5`-side of the class `p`. -/
abbrev in5 (p : ℤ × ℕ) (x : ℕ) : Prop := inBall 5 e5 p x

instance (ℓ : ℕ) (e : ℕ → ℕ) (p : ℤ × ℕ) : DecidablePred (inBall ℓ e p) :=
  fun x => by unfold inBall; infer_instance

/-- A ball of radius `ℓ^-e` (`e ≤ A`) meets `range ℓ^A` in at most `ℓ^A · ℓ^-e` points. -/
theorem card_ball_le (ℓ : ℕ) (hℓ : 0 < ℓ) (e : ℕ → ℕ) (A : ℕ) (p : ℤ × ℕ) (hp : e p.2 ≤ A) :
    (((range (ℓ ^ A)).filter (inBall ℓ e p)).card : ℚ) ≤ (ℓ : ℚ) ^ A * (1 / ℓ) ^ e p.2 := by
  have h := card_filter_ball_le ℓ A (e p.2) hℓ hp p.1
  have h' : (((range (ℓ ^ A)).filter (inBall ℓ e p)).card : ℚ) ≤ ((ℓ ^ (A - e p.2) : ℕ) : ℚ) := by
    exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  have hℓ' : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  rw [Nat.cast_pow, one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hℓ'),
    ← pow_add, Nat.sub_add_cancel hp]

/-- The complement of a family of balls has density at least `1 − Σ ℓ^-e`. -/
theorem card_compl_balls (ℓ : ℕ) (hℓ : 0 < ℓ) (e : ℕ → ℕ) (A : ℕ) (P : Finset (ℤ × ℕ))
    (hP : ∀ p ∈ P, e p.2 ≤ A) (π : ℚ) (hπ : ∑ p ∈ P, (1 / (ℓ : ℚ)) ^ e p.2 ≤ π) :
    (ℓ : ℚ) ^ A * (1 - π) ≤
      (((range (ℓ ^ A)).filter (fun x => ∀ p ∈ P, ¬ inBall ℓ e p x)).card : ℚ) := by
  classical
  set X := (range (ℓ ^ A)).filter (fun x => ∀ p ∈ P, ¬ inBall ℓ e p x)
  have hsub : range (ℓ ^ A) ⊆ X ∪ P.biUnion (fun p => (range (ℓ ^ A)).filter (inBall ℓ e p)) := by
    intro x hx
    by_cases h : ∀ p ∈ P, ¬ inBall ℓ e p x
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    · push_neg at h
      obtain ⟨p, hp, hpx⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hx, hpx⟩⟩)
  have h1 : ((ℓ ^ A : ℕ) : ℚ) ≤ X.card + ∑ p ∈ P, (((range (ℓ ^ A)).filter (inBall ℓ e p)).card : ℚ) := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    rw [card_range] at this
    exact_mod_cast this
  have h2 : ∑ p ∈ P, (((range (ℓ ^ A)).filter (inBall ℓ e p)).card : ℚ) ≤ (ℓ : ℚ) ^ A * π := by
    calc _ ≤ ∑ p ∈ P, (ℓ : ℚ) ^ A * (1 / ℓ) ^ e p.2 :=
          sum_le_sum fun p hp => card_ball_le ℓ hℓ e A p (hP p hp)
      _ = (ℓ : ℚ) ^ A * ∑ p ∈ P, (1 / (ℓ : ℚ)) ^ e p.2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hπ (by positivity)
  push_cast at h1
  nlinarith

/-- On a set of density `≥ 1 − π`, a ball of radius `ℓ^-e` has relative mass `≤ η ℓ^-e` when
`η (1 − π) ≥ 1`, i.e. `≤ P(T ≥ e)`. -/
theorem card_ball_in_le (ℓ : ℕ) (hℓ : 0 < ℓ) (e : ℕ → ℕ) (A : ℕ) (X : Finset ℕ)
    (hX : X ⊆ range (ℓ ^ A)) (π η : ℚ) (hXc : (ℓ : ℚ) ^ A * (1 - π) ≤ X.card)
    (hη : 1 ≤ η * (1 - π)) (hη0 : 0 ≤ η) (p : ℤ × ℕ) (hp : e p.2 ≤ A) :
    ((X.filter (inBall ℓ e p)).card : ℚ) ≤ X.card * tailQ η ℓ (e p.2) := by
  unfold tailQ
  split_ifs with h0
  · rw [mul_one]; exact_mod_cast card_filter_le _ _
  · have h1 : ((X.filter (inBall ℓ e p)).card : ℚ) ≤ (ℓ : ℚ) ^ A * (1 / ℓ) ^ e p.2 :=
      le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ hX))
        (card_ball_le ℓ hℓ e A p hp)
    have hpos : (0 : ℚ) ≤ (ℓ : ℚ) ^ A * (1 / ℓ) ^ e p.2 := by positivity
    have hπ1 : 0 ≤ 1 - π := by
      by_contra h; push_neg at h; nlinarith
    calc _ ≤ (ℓ : ℚ) ^ A * (1 / ℓ) ^ e p.2 * (η * (1 - π)) := by nlinarith
      _ = (ℓ : ℚ) ^ A * (1 - π) * (η * (1 / ℓ) ^ e p.2) := by ring
      _ ≤ X.card * (η * (1 / ℓ) ^ e p.2) := by
          apply mul_le_mul_of_nonneg_right hXc; positivity
      _ = _ := by rw [one_div, inv_pow, div_eq_mul_inv]

/-- The nested Kraft function of `S`: `G_S(t₂, t₃) = Σ 5^-c` over the classes of `S` with
`c ≥ 1`, `a ≤ t₂`, `b ≤ t₃`. -/
def GS (S : CongruenceSystem) (t₂ t₃ : ℕ) : ℚ :=
  ∑ p ∈ S.filter (fun p => 1 ≤ e5 p.2),
    if e2 p.2 ≤ t₂ ∧ e3 p.2 ≤ t₃ then (1 / 5 : ℚ) ^ e5 p.2 else 0

/-- Chinese remainder step: a covering covers every point of the box product. -/
theorem cover_point (S : CongruenceSystem) (hcov : IsCovering S)
    (hsm : ∀ p ∈ S, IsSmooth235 p.2) (A B C : ℕ)
    (hA : ∀ p ∈ S, e2 p.2 ≤ A) (hB : ∀ p ∈ S, e3 p.2 ≤ B) (hC : ∀ p ∈ S, e5 p.2 ≤ C)
    (x₂ x₃ x₅ : ℕ) : ∃ p ∈ S, in2 p x₂ ∧ in3 p x₃ ∧ in5 p x₅ := by
  have co23 : Nat.Coprime (2 ^ A) (3 ^ B) := Nat.Coprime.pow _ _ (by norm_num)
  have co5 : Nat.Coprime (2 ^ A * 3 ^ B) (5 ^ C) :=
    Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow _ _ (by norm_num), Nat.Coprime.pow _ _ (by norm_num)⟩
  obtain ⟨k₁, hk₁2, hk₁3⟩ := Nat.chineseRemainder co23 x₂ x₃
  obtain ⟨k, hk, hk5⟩ := Nat.chineseRemainder co5 k₁ x₅
  have hk2 : (k : ℤ) ≡ x₂ [ZMOD (2 : ℤ) ^ A] := by
    have := (Nat.ModEq.of_mul_right _ hk).trans hk₁2
    exact_mod_cast (Int.natCast_modEq_iff).2 this
  have hk3 : (k : ℤ) ≡ x₃ [ZMOD (3 : ℤ) ^ B] := by
    have := (Nat.ModEq.of_mul_left _ hk).trans hk₁3
    exact_mod_cast (Int.natCast_modEq_iff).2 this
  have hk5' : (k : ℤ) ≡ x₅ [ZMOD (5 : ℤ) ^ C] := by
    exact_mod_cast (Int.natCast_modEq_iff).2 hk5
  obtain ⟨p, hp, hkp⟩ := hcov k
  have hm := smooth_eq (hsm p hp)
  have hm' : ((p.2 : ℕ) : ℤ) = (2 : ℤ) ^ e2 p.2 * 3 ^ e3 p.2 * 5 ^ e5 p.2 := by
    conv_lhs => rw [hm]
    push_cast; ring
  rw [hm'] at hkp
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · have h1 : (k : ℤ) ≡ p.1 [ZMOD (2 : ℤ) ^ e2 p.2] := Int.ModEq.of_dvd ⟨3 ^ e3 p.2 * 5 ^ e5 p.2, by ring⟩ hkp
    have h2 := Int.ModEq.of_dvd (pow_dvd_pow 2 (hA p hp)) hk2
    exact h2.symm.trans h1
  · have h1 : (k : ℤ) ≡ p.1 [ZMOD (3 : ℤ) ^ e3 p.2] := Int.ModEq.of_dvd ⟨2 ^ e2 p.2 * 5 ^ e5 p.2, by ring⟩ hkp
    have h2 := Int.ModEq.of_dvd (pow_dvd_pow 3 (hB p hp)) hk3
    exact h2.symm.trans h1
  · have h1 : (k : ℤ) ≡ p.1 [ZMOD (5 : ℤ) ^ e5 p.2] := Int.ModEq.of_dvd ⟨2 ^ e2 p.2 * 3 ^ e3 p.2, by ring⟩ hkp
    have h2 := Int.ModEq.of_dvd (pow_dvd_pow 5 (hC p hp)) hk5'
    exact h2.symm.trans h1

/-- **Kraft in the `5`-direction.**  If no class with `c = 0` contains `(x₂, x₃)`, the classes
with `c ≥ 1` must cover the whole `5`-fibre over it, so their Kraft sum is `≥ 1`. -/
theorem fibre_kraft (S : CongruenceSystem) (hcov : IsCovering S)
    (hsm : ∀ p ∈ S, IsSmooth235 p.2) (A B C : ℕ)
    (hA : ∀ p ∈ S, e2 p.2 ≤ A) (hB : ∀ p ∈ S, e3 p.2 ≤ B) (hC : ∀ p ∈ S, e5 p.2 ≤ C)
    (x₂ x₃ : ℕ) (hno : ∀ p ∈ S, e5 p.2 = 0 → ¬ (in2 p x₂ ∧ in3 p x₃)) :
    1 ≤ ∑ p ∈ S.filter (fun p => 1 ≤ e5 p.2),
      if in2 p x₂ ∧ in3 p x₃ then (1 / 5 : ℚ) ^ e5 p.2 else 0 := by
  classical
  set P := (S.filter (fun p => 1 ≤ e5 p.2)).filter (fun p => in2 p x₂ ∧ in3 p x₃)
  have hsub : range (5 ^ C) ⊆ P.biUnion (fun p => (range (5 ^ C)).filter (in5 p)) := by
    intro x hx
    obtain ⟨p, hp, h2, h3, h5⟩ := cover_point S hcov hsm A B C hA hB hC x₂ x₃ x
    have hc : 1 ≤ e5 p.2 := by
      by_contra h; exact hno p hp (by omega) ⟨h2, h3⟩
    exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_filter.2 ⟨hp, hc⟩, h2, h3⟩, mem_filter.2 ⟨hx, h5⟩⟩
  have h1 : ((5 ^ C : ℕ) : ℚ) ≤ ∑ p ∈ P, (((range (5 ^ C)).filter (in5 p)).card : ℚ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    rw [card_range] at this
    exact_mod_cast this
  have h2 : ∑ p ∈ P, (((range (5 ^ C)).filter (in5 p)).card : ℚ) ≤
      ∑ p ∈ P, ((5 : ℕ) : ℚ) ^ C * (1 / ((5 : ℕ) : ℚ)) ^ e5 p.2 :=
    sum_le_sum fun p hp => card_ball_le 5 (by norm_num) e5 C p
      (hC p (mem_filter.1 (mem_filter.1 hp).1).1)
  rw [← mul_sum] at h2
  have h3 := h1.trans h2
  push_cast at h3
  have h5 : (0 : ℚ) < 5 ^ C := by positivity
  have h4 : 1 ≤ ∑ p ∈ P, (1 / 5 : ℚ) ^ e5 p.2 := by
    by_contra h; push_neg at h; nlinarith
  rw [sum_filter] at h4
  exact h4

/-- **The criterion, raw form (`NOTE.md` Prop 3).**  For a finite distinct covering with
`5`-smooth moduli of depths `≤ (A, B, C)`, and `η_p (1 − π_p) ≥ 1` where `π_p` bounds the
density of the pure `p`-power classes,
`1 ≤ Σ_{mixed} P(T₂ ≥ a) P(T₃ ≥ b) + E (G_S(T₂, T₃) − δ)₊ / (1 − δ)`. -/
theorem core_criterion (S : CongruenceSystem) (hcov : IsCovering S)
    (hsm : ∀ p ∈ S, IsSmooth235 p.2) (A B C : ℕ)
    (hA : ∀ p ∈ S, e2 p.2 ≤ A) (hB : ∀ p ∈ S, e3 p.2 ≤ B) (hC : ∀ p ∈ S, e5 p.2 ≤ C)
    (η₂ η₃ π₂ π₃ δ : ℚ)
    (hπ₂ : ∑ p ∈ S.filter (fun p => e3 p.2 = 0 ∧ e5 p.2 = 0), (1 / 2 : ℚ) ^ e2 p.2 ≤ π₂)
    (hπ₃ : ∑ p ∈ S.filter (fun p => e2 p.2 = 0 ∧ e5 p.2 = 0), (1 / 3 : ℚ) ^ e3 p.2 ≤ π₃)
    (hπ₂1 : π₂ < 1) (hπ₃1 : π₃ < 1) (hη₂ : 1 ≤ η₂ * (1 - π₂)) (hη₃ : 1 ≤ η₃ * (1 - π₃))
    (hη₂2 : η₂ ≤ 2) (hη₃3 : η₃ ≤ 3) (hδ1 : δ < 1) :
    1 ≤ ∑ p ∈ S.filter (fun p => e5 p.2 = 0 ∧ 1 ≤ e2 p.2 ∧ 1 ≤ e3 p.2),
          tailQ η₂ 2 (e2 p.2) * tailQ η₃ 3 (e3 p.2) +
        (∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
          lawQ η₂ 2 A t₂ * lawQ η₃ 3 B t₃ * max (GS S t₂ t₃ - δ) 0) / (1 - δ) := by
  classical
  have hη₂0 : 0 ≤ η₂ := by nlinarith
  have hη₃0 : 0 ≤ η₃ := by nlinarith
  set P₂ := S.filter (fun p => e3 p.2 = 0 ∧ e5 p.2 = 0)
  set P₃ := S.filter (fun p => e2 p.2 = 0 ∧ e5 p.2 = 0)
  set Smix := S.filter (fun p => e5 p.2 = 0 ∧ 1 ≤ e2 p.2 ∧ 1 ≤ e3 p.2)
  set S₁ := S.filter (fun p => 1 ≤ e5 p.2)
  set X₂ := (range (2 ^ A)).filter (fun x => ∀ p ∈ P₂, ¬ inBall 2 e2 p x)
  set X₃ := (range (3 ^ B)).filter (fun x => ∀ p ∈ P₃, ¬ inBall 3 e3 p x)
  have hX₂c : ((2 : ℕ) : ℚ) ^ A * (1 - π₂) ≤ X₂.card :=
    card_compl_balls 2 (by norm_num) e2 A P₂ (fun p hp => hA p (mem_filter.1 hp).1) π₂
      (by exact_mod_cast hπ₂)
  have hX₃c : ((3 : ℕ) : ℚ) ^ B * (1 - π₃) ≤ X₃.card :=
    card_compl_balls 3 (by norm_num) e3 B P₃ (fun p hp => hB p (mem_filter.1 hp).1) π₃
      (by exact_mod_cast hπ₃)
  have hp2 : (0 : ℚ) < 2 ^ A := by positivity
  have hp3 : (0 : ℚ) < 3 ^ B := by positivity
  have hX₂pos : (0 : ℚ) < X₂.card := lt_of_lt_of_le (by push_cast; nlinarith) hX₂c
  have hX₃pos : (0 : ℚ) < X₃.card := lt_of_lt_of_le (by push_cast; nlinarith) hX₃c
  have hball₂ : ∀ p ∈ S, ((X₂.filter (in2 p)).card : ℚ) ≤ X₂.card * tailQ η₂ 2 (e2 p.2) :=
    fun p hp => card_ball_in_le 2 (by norm_num) e2 A X₂ (filter_subset _ _) π₂ η₂ hX₂c hη₂
      hη₂0 p (hA p hp)
  have hball₃ : ∀ p ∈ S, ((X₃.filter (in3 p)).card : ℚ) ≤ X₃.card * tailQ η₃ 3 (e3 p.2) :=
    fun p hp => card_ball_in_le 3 (by norm_num) e3 B X₃ (filter_subset _ _) π₃ η₃ hX₃c hη₃
      hη₃0 p (hB p hp)
  -- the Kraft function and the mixed indicator
  set F : ℕ → ℕ → ℚ := fun x₂ x₃ => ∑ p ∈ S₁,
    if in2 p x₂ ∧ in3 p x₃ then (1 / 5 : ℚ) ^ e5 p.2 else 0 with hF
  set M : ℕ → ℕ → ℚ := fun x₂ x₃ => ∑ p ∈ Smix, if in2 p x₂ ∧ in3 p x₃ then (1 : ℚ) else 0
    with hM
  have hδ' : 0 < 1 - δ := by linarith
  -- pointwise: every point of `X₂ × X₃` is mixed-covered or has Kraft sum `≥ 1`
  have hpt : ∀ x₂ ∈ X₂, ∀ x₃ ∈ X₃, 1 ≤ M x₂ x₃ + max (F x₂ x₃ - δ) 0 / (1 - δ) := by
    intro x₂ hx₂ x₃ hx₃
    have hM0 : 0 ≤ M x₂ x₃ := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hH0 : 0 ≤ max (F x₂ x₃ - δ) 0 / (1 - δ) := div_nonneg (le_max_right _ _) hδ'.le
    by_cases hmix : ∃ p ∈ Smix, in2 p x₂ ∧ in3 p x₃
    · obtain ⟨p, hp, hpx⟩ := hmix
      have : 1 ≤ M x₂ x₃ := by
        have := single_le_sum (f := fun p => if in2 p x₂ ∧ in3 p x₃ then (1 : ℚ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hp
        rw [if_pos hpx] at this; exact this
      linarith
    · have hno : ∀ p ∈ S, e5 p.2 = 0 → ¬ (in2 p x₂ ∧ in3 p x₃) := by
        intro p hp h5 hpx
        by_cases h3 : e3 p.2 = 0
        · exact (mem_filter.1 hx₂).2 p (mem_filter.2 ⟨hp, h3, h5⟩) hpx.1
        by_cases h2 : e2 p.2 = 0
        · exact (mem_filter.1 hx₃).2 p (mem_filter.2 ⟨hp, h2, h5⟩) hpx.2
        exact hmix ⟨p, mem_filter.2 ⟨hp, h5, by omega, by omega⟩, hpx⟩
      have hF1 := fibre_kraft S hcov hsm A B C hA hB hC x₂ x₃ hno
      have : 1 ≤ max (F x₂ x₃ - δ) 0 / (1 - δ) := by
        rw [le_div_iff₀ hδ', one_mul]
        exact le_trans (by simp only [hF]; linarith) (le_max_left _ _)
      linarith
  -- the mixed part: union bound
  have hmixsum : ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, M x₂ x₃ ≤ X₂.card * X₃.card *
      ∑ p ∈ Smix, tailQ η₂ 2 (e2 p.2) * tailQ η₃ 3 (e3 p.2) := by
    have heq : ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, M x₂ x₃ =
        ∑ p ∈ Smix, ((X₂.filter (in2 p)).card : ℚ) * ((X₃.filter (in3 p)).card : ℚ) := by
      simp only [hM]
      rw [sum_congr rfl fun x₂ _ => sum_comm, sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_boole, ← sum_boole, sum_mul_sum]
      refine sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ => ?_
      by_cases h1 : in2 p x₂ <;> by_cases h2 : in3 p x₃ <;> simp [h1, h2]
    rw [heq, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpS := (mem_filter.1 hp).1
    have h1 := hball₂ p hpS
    have h2 := hball₃ p hpS
    have h0 : (0 : ℚ) ≤ (X₃.filter (in3 p)).card := by positivity
    have ht : 0 ≤ tailQ η₂ 2 (e2 p.2) := tailQ_nonneg hη₂0 _ _
    calc _ ≤ (X₂.card * tailQ η₂ 2 (e2 p.2)) * ((X₃.filter (in3 p)).card : ℚ) :=
          mul_le_mul_of_nonneg_right h1 h0
      _ ≤ (X₂.card * tailQ η₂ 2 (e2 p.2)) * (X₃.card * tailQ η₃ 3 (e3 p.2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  -- the Kraft part: lemma 2
  have hkraft := lemma2 (fun t => max (t - δ) 0) (incrMono_hinge δ) X₂ X₃ S₁ in2 in3
    (fun p => (1 / 5 : ℚ) ^ e5 p.2) (fun _ _ => by positivity) (fun p => e2 p.2)
    (fun p => e3 p.2) A B (lawQ η₂ 2 A) (lawQ η₃ 3 B) (sum_lawQ _ _ _) (sum_lawQ _ _ _)
    (fun t => lawQ_nonneg hη₃0 (ℓ := 3) (by norm_num) (by push_cast; linarith) B t)
    (fun p hp => by
      rw [sum_lawQ_ge _ _ _ _ (hA p (mem_filter.1 hp).1)]
      exact hball₂ p (mem_filter.1 hp).1)
    (fun p hp => by
      rw [sum_lawQ_ge _ _ _ _ (hB p (mem_filter.1 hp).1)]
      exact hball₃ p (mem_filter.1 hp).1)
  -- assemble
  set E := ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
          lawQ η₂ 2 A t₂ * lawQ η₃ 3 B t₃ * max (GS S t₂ t₃ - δ) 0 with hE
  set Lm := ∑ p ∈ Smix, tailQ η₂ 2 (e2 p.2) * tailQ η₃ 3 (e3 p.2)
  have hkraft' : ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, max (F x₂ x₃ - δ) 0 ≤ X₂.card * X₃.card * E := hkraft
  have htot : (X₂.card : ℚ) * X₃.card ≤ X₂.card * X₃.card * Lm + X₂.card * X₃.card * E / (1 - δ) := by
    calc (X₂.card : ℚ) * X₃.card = ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, (1 : ℚ) := by simp
      _ ≤ ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, (M x₂ x₃ + max (F x₂ x₃ - δ) 0 / (1 - δ)) :=
          sum_le_sum fun x₂ hx₂ => sum_le_sum fun x₃ hx₃ => hpt x₂ hx₂ x₃ hx₃
      _ = ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, M x₂ x₃ +
            (∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, max (F x₂ x₃ - δ) 0) / (1 - δ) := by
          rw [sum_div]; simp_rw [sum_div, ← sum_add_distrib]
      _ ≤ _ := by
          have h2 : (∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, max (F x₂ x₃ - δ) 0) / (1 - δ) ≤
              X₂.card * X₃.card * E / (1 - δ) := div_le_div_of_nonneg_right hkraft' hδ'.le
          have h1 : ∑ x₂ ∈ X₂, ∑ x₃ ∈ X₃, M x₂ x₃ ≤ X₂.card * X₃.card * Lm := hmixsum
          linarith
  have hn : (0 : ℚ) < X₂.card * X₃.card := mul_pos hX₂pos hX₃pos
  have : (X₂.card : ℚ) * X₃.card * 1 ≤ X₂.card * X₃.card * (Lm + E / (1 - δ)) := by
    rw [mul_one, mul_add, ← mul_div_assoc]; exact htot
  exact le_of_mul_le_mul_left this hn

end LeanFormalizations.CoveringSmooth235
