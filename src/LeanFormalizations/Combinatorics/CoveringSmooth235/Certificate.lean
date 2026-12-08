/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Criterion

/-!
# The computable certificate

A `Spec` fixes the least modulus `K`, exponent caps (`none` = uncapped), a list of deleted moduli
and the Markov parameter `δ`.  `Spec.bound` is an exact rational, mirrored in
`scripts/covering-smooth235/lean_mirror.py`:

* `π₂, π₃, L_mix, E G` in closed form: products of one-dimensional geometric sums minus the
  finite exceptional set of shapes in `[0,4]³` (moduli `< K`, or deleted);
* `E (δ − G)₊` by brute force over the law of `(min (T₂, 4), min (T₃, 4))`, with `G` truncated to
  the shapes in `[0,4]³` (this only increases the bound).

`Spec.ok` checks the side conditions and `bound < 1`; it is decided by the kernel.
-/

namespace LeanFormalizations.CoveringSmooth235

open Finset

/-- A shape `(a, b, c)`: the modulus `2^a 3^b 5^c`. -/
abbrev Shape := ℕ × ℕ × ℕ

/-- The modulus of a shape. -/
def Shape.mod (s : Shape) : ℕ := 2 ^ s.1 * 3 ^ s.2.1 * 5 ^ s.2.2

/-- `cap` allows the exponent `e`. -/
def capOK : Option ℕ → ℕ → Bool
  | none, _ => true
  | some c, e => decide (e ≤ c)

/-- The box of shapes `[0,A] × [0,B] × [0,C]`. -/
def shapeBox (A B C : ℕ) : Finset Shape := range (A + 1) ×ˢ range (B + 1) ×ˢ range (C + 1)

/-- `Σ_{lo ≤ e ≤ cap} ℓ^-e` in closed form. -/
def geo (ℓ : ℕ) (cap : Option ℕ) (lo : ℕ) : ℚ :=
  match cap with
  | none => (1 / (ℓ : ℚ)) ^ lo * ℓ / (ℓ - 1)
  | some c => if c < lo then 0 else ((1 / (ℓ : ℚ)) ^ lo - (1 / (ℓ : ℚ)) ^ (c + 1)) * ℓ / (ℓ - 1)

/-- The data of one application of the criterion. -/
structure Spec where
  K : ℕ
  cA : Option ℕ
  cB : Option ℕ
  cC : Option ℕ
  drop : List ℕ
  δ : ℚ

namespace Spec

variable (σ : Spec)

/-- The shape is within the caps. -/
def inCaps (s : Shape) : Bool := capOK σ.cA s.1 && capOK σ.cB s.2.1 && capOK σ.cC s.2.2

/-- An exceptional shape: in `[0,4]³` and either below `K` or deleted. -/
def bad (s : Shape) : Bool :=
  (decide (s.1 ≤ 4) && decide (s.2.1 ≤ 4) && decide (s.2.2 ≤ 4)) &&
    (decide (s.mod < σ.K) || σ.drop.contains s.mod)

/-- The allowed shapes. -/
def allowed (s : Shape) : Bool := σ.inCaps s && !σ.bad s

/-- The exceptional shapes within the caps. -/
def exc : Finset Shape := (shapeBox 4 4 4).filter (fun s => σ.inCaps s && σ.bad s)

/-- Density bound for the pure `2`-power classes. -/
def pi2 : ℚ := geo 2 σ.cA 0 -
  ∑ s ∈ σ.exc, if s.2.1 = 0 ∧ s.2.2 = 0 then (1 / 2 : ℚ) ^ s.1 else 0
/-- Density bound for the pure `3`-power classes. -/
def pi3 : ℚ := geo 3 σ.cB 0 -
  ∑ s ∈ σ.exc, if s.1 = 0 ∧ s.2.2 = 0 then (1 / 3 : ℚ) ^ s.2.1 else 0

/-- `η₂ = 1/(1 − π₂)`. -/
def eta2 : ℚ := 1 / (1 - σ.pi2)
/-- `η₃ = 1/(1 − π₃)`. -/
def eta3 : ℚ := 1 / (1 - σ.pi3)

/-- Union bound for the mixed `3`-smooth classes. -/
def Lm : ℚ := σ.eta2 * geo 2 σ.cA 1 * (σ.eta3 * geo 3 σ.cB 1) -
  ∑ s ∈ σ.exc, if s.2.2 = 0 ∧ 1 ≤ s.1 ∧ 1 ≤ s.2.1 then
    tailQ σ.eta2 2 s.1 * tailQ σ.eta3 3 s.2.1 else 0

/-- `E G(T₂, T₃)`. -/
def EG : ℚ := (1 + σ.eta2 * geo 2 σ.cA 1) * (1 + σ.eta3 * geo 3 σ.cB 1) * geo 5 σ.cC 1 -
  ∑ s ∈ σ.exc, if 1 ≤ s.2.2 then
    (1 / 5 : ℚ) ^ s.2.2 * (tailQ σ.eta2 2 s.1 * tailQ σ.eta3 3 s.2.1) else 0

/-- `G` truncated to the allowed shapes in `[0,4]³`. -/
def G4 (u₂ u₃ : ℕ) : ℚ :=
  ∑ s ∈ shapeBox 4 4 4,
    if σ.allowed s ∧ 1 ≤ s.2.2 ∧ s.1 ≤ u₂ ∧ s.2.1 ≤ u₃ then (1 / 5 : ℚ) ^ s.2.2 else 0

/-- `E (δ − G)₊` over the law of `(min (T₂, 4), min (T₃, 4))`. -/
def Eneg : ℚ :=
  ∑ u₂ ∈ range 5, ∑ u₃ ∈ range 5,
    lawQ σ.eta2 2 4 u₂ * lawQ σ.eta3 3 4 u₃ * max (σ.δ - σ.G4 u₂ u₃) 0

/-- The certified bound `L_mix + (E G − δ + E (δ − G)₊)/(1 − δ)`. -/
def bound : ℚ := σ.Lm + (σ.EG - σ.δ + σ.Eneg) / (1 - σ.δ)

/-- All side conditions and `bound < 1`. -/
def ok : Bool :=
  decide (σ.pi2 < 1) && decide (σ.pi3 < 1) && decide (σ.eta2 ≤ 2) && decide (σ.eta3 ≤ 3) &&
    decide (σ.δ < 1) && decide (σ.bound < 1)

end Spec

/-! ## Soundness lemmas -/

/-- The truncated geometric sum is at most its closed form. -/
theorem geo_sum_le (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (cap : Option ℕ) (lo n : ℕ) :
    ∑ e ∈ range (n + 1), (if capOK cap e = true ∧ lo ≤ e then (1 / (ℓ : ℚ)) ^ e else 0) ≤
      geo ℓ cap lo := by
  have hℓ' : (2 : ℚ) ≤ ℓ := by exact_mod_cast hℓ
  set r : ℚ := 1 / ℓ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have hgeo : ∀ m, r ^ m * ℓ / (ℓ - 1) = r ^ m / (1 - r) := by
    intro m; rw [hr]; field_simp
  rw [← sum_filter]
  cases cap with
  | none =>
    have hsub : (range (n + 1)).filter (fun e => capOK none e = true ∧ lo ≤ e) ⊆ Ico lo (n + 1) := by
      intro e he; simp only [mem_filter, mem_range] at he; exact mem_Ico.2 ⟨he.2.2, he.1⟩
    calc _ ≤ ∑ e ∈ Ico lo (n + 1), r ^ e :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
      _ ≤ r ^ lo / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
      _ = geo ℓ none lo := by simp only [geo]; rw [hgeo]
  | some c =>
    simp only [geo]
    split_ifs with hc
    · have : (range (n + 1)).filter (fun e => capOK (some c) e = true ∧ lo ≤ e) = ∅ := by
        ext e; simp only [mem_filter, mem_range, capOK, decide_eq_true_eq, notMem_empty,
          iff_false, not_and]; intro _ h1 h2; omega
      rw [this, sum_empty]
    · have hsub : (range (n + 1)).filter (fun e => capOK (some c) e = true ∧ lo ≤ e) ⊆
          Ico lo (c + 1) := by
        intro e he; simp only [mem_filter, mem_range, capOK, decide_eq_true_eq] at he
        exact mem_Ico.2 ⟨he.2.2, by omega⟩
      calc _ ≤ ∑ e ∈ Ico lo (c + 1), r ^ e :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
        _ = (r ^ lo - r ^ (c + 1)) / (1 - r) := geom_sum_Ico' hr1.ne (by omega)
        _ = _ := by
          have h1 : (ℓ : ℚ) - 1 ≠ 0 := by linarith
          have h2 : (ℓ : ℚ) ≠ 0 := by linarith
          rw [hr]; field_simp

/-- The law of `min (T, A)` pushed to `min (·, N)` is the law of `min (T, N)`. -/
theorem sum_lawQ_min (η : ℚ) (ℓ N A : ℕ) (hNA : N ≤ A) (h : ℕ → ℚ) :
    ∑ t ∈ range (A + 1), lawQ η ℓ A t * h (min t N) =
      ∑ u ∈ range (N + 1), lawQ η ℓ N u * h u := by
  have hIco : ∑ t ∈ Ico N (A + 1), lawQ η ℓ A t = tailQ η ℓ N := by
    rw [← sum_lawQ_ge η ℓ A N hNA]
    congr 1; ext t; simp only [mem_Ico, mem_filter, mem_range]; omega
  rw [← sum_range_add_sum_Ico _ (by omega : N ≤ A + 1), sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.1 ht
    rw [min_eq_left ht'.le, lawQ, lawQ, if_pos (by omega), if_pos ht']
  · rw [sum_congr rfl (g := fun t => lawQ η ℓ A t * h N) (fun t ht => by
      rw [min_eq_right (mem_Ico.1 ht).1]), ← sum_mul, hIco, lawQ, if_neg (lt_irrefl N)]

/-- Factorisation of a box sum over the allowed shapes: product of capped one-dimensional sums,
minus the exceptional shapes. -/
theorem box_sum_eq (σ : Spec) (A B C : ℕ) (hA : 4 ≤ A) (hB : 4 ≤ B) (hC : 4 ≤ C)
    (g₁ g₂ g₃ : ℕ → ℚ) :
    ∑ s ∈ shapeBox A B C, (if σ.allowed s = true then g₁ s.1 * g₂ s.2.1 * g₃ s.2.2 else 0) =
      (∑ a ∈ range (A + 1), if capOK σ.cA a = true then g₁ a else 0) *
      (∑ b ∈ range (B + 1), if capOK σ.cB b = true then g₂ b else 0) *
      (∑ c ∈ range (C + 1), if capOK σ.cC c = true then g₃ c else 0) -
      ∑ s ∈ σ.exc, g₁ s.1 * g₂ s.2.1 * g₃ s.2.2 := by
  have hsplit : ∀ s : Shape, (if σ.allowed s = true then g₁ s.1 * g₂ s.2.1 * g₃ s.2.2 else 0) =
      (if capOK σ.cA s.1 = true then g₁ s.1 else 0) * (if capOK σ.cB s.2.1 = true then g₂ s.2.1 else 0) *
        (if capOK σ.cC s.2.2 = true then g₃ s.2.2 else 0) -
      (if (σ.inCaps s && σ.bad s) = true then g₁ s.1 * g₂ s.2.1 * g₃ s.2.2 else 0) := by
    intro s
    simp only [Spec.allowed, Spec.inCaps]
    by_cases h1 : capOK σ.cA s.1 = true <;> by_cases h2 : capOK σ.cB s.2.1 = true <;>
      by_cases h3 : capOK σ.cC s.2.2 = true <;> by_cases h4 : σ.bad s = true <;>
      simp [h1, h2, h3, h4]
  rw [sum_congr rfl fun s _ => hsplit s, sum_sub_distrib]
  congr 1
  · rw [shapeBox, sum_product, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
  · rw [Spec.exc, sum_filter]
    symm
    apply sum_subset
    · intro s hs
      simp only [shapeBox, mem_product, mem_range] at hs ⊢
      omega
    · intro s _ hs
      rw [if_neg]
      intro h
      apply hs
      simp only [Bool.and_eq_true, Spec.bad, decide_eq_true_eq] at h
      simp only [shapeBox, mem_product, mem_range]
      omega

/-- The shape `(a, b, c)` of the modulus of a congruence. -/
def shape (p : ℤ × ℕ) : Shape := (e2 p.2, e3 p.2, e5 p.2)

/-- Distinct moduli have distinct shapes, so a sum over `S` is at most the sum over the allowed
shapes of the box. -/
theorem sum_shape_le (σ : Spec) (S : CongruenceSystem) (hinj : Set.InjOn Prod.snd (S : Set (ℤ × ℕ)))
    (hsm : ∀ p ∈ S, IsSmooth235 p.2) (A B C : ℕ)
    (hA : ∀ p ∈ S, e2 p.2 ≤ A) (hB : ∀ p ∈ S, e3 p.2 ≤ B) (hC : ∀ p ∈ S, e5 p.2 ≤ C)
    (hall : ∀ p ∈ S, σ.allowed (shape p) = true) (Q : Shape → Prop) [DecidablePred Q]
    (f : Shape → ℚ) (hf : ∀ s, 0 ≤ f s) :
    ∑ p ∈ S.filter (fun p => Q (shape p)), f (shape p) ≤
      ∑ s ∈ shapeBox A B C, if σ.allowed s = true ∧ Q s then f s else 0 := by
  have hinj' : Set.InjOn shape ((S.filter (fun p => Q (shape p))) : Set (ℤ × ℕ)) := by
    intro p hp p' hp' h
    have hp := (mem_filter.1 hp).1
    have hp' := (mem_filter.1 hp').1
    apply hinj hp hp'
    simp only [shape, Prod.mk.injEq] at h
    rw [smooth_eq (hsm p hp), smooth_eq (hsm p' hp'), h.1, h.2.1, h.2.2]
  rw [← sum_image (f := f) hinj', ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => hf _
  intro s hs
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
  obtain ⟨hpS, hQ⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨?_, hall p hpS, hQ⟩
  simp only [shapeBox, shape, mem_product, mem_range]
  exact ⟨Nat.lt_succ_of_le (hA p hpS), Nat.lt_succ_of_le (hB p hpS), Nat.lt_succ_of_le (hC p hpS)⟩

theorem capOK_zero (cap : Option ℕ) : capOK cap 0 = true := by
  cases cap <;> simp [capOK]

theorem sum_cap_indicator_zero (cap : Option ℕ) (n : ℕ) :
    ∑ b ∈ range (n + 1), (if capOK cap b = true then (if b = 0 then (1 : ℚ) else 0) else 0) = 1 := by
  rw [sum_eq_single 0]
  · simp [capOK_zero]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_range.2 (Nat.succ_pos n)) h

theorem geo_sum_le' (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (cap : Option ℕ) (lo n : ℕ) :
    ∑ e ∈ range (n + 1), (if capOK cap e = true then
      (if lo ≤ e then (1 / (ℓ : ℚ)) ^ e else 0) else 0) ≤ geo ℓ cap lo := by
  refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) (geo_sum_le ℓ hℓ cap lo n)
  by_cases h1 : capOK cap e = true <;> by_cases h2 : lo ≤ e <;> simp [h1, h2]

theorem tail_sum_le {η : ℚ} (hη : 0 ≤ η) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (cap : Option ℕ) (n : ℕ) :
    ∑ a ∈ range (n + 1), (if capOK cap a = true then tailQ η ℓ a else 0) ≤
      1 + η * geo ℓ cap 1 := by
  have h : ∀ a, (if capOK cap a = true then tailQ η ℓ a else 0) =
      (if capOK cap a = true then (if a = 0 then (1 : ℚ) else 0) else 0) +
      η * (if capOK cap a = true then (if 1 ≤ a then (1 / (ℓ : ℚ)) ^ a else 0) else 0) := by
    intro a
    by_cases h1 : capOK cap a = true <;> by_cases h2 : a = 0 <;> simp [h1, h2, tailQ] <;>
      first | omega | (rw [if_pos (by omega)]; field_simp)
  rw [sum_congr rfl fun a _ => h a, sum_add_distrib, ← mul_sum, sum_cap_indicator_zero]
  gcongr
  exact geo_sum_le' ℓ hℓ cap 1 n

theorem tail_sum_pos_le {η : ℚ} (hη : 0 ≤ η) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (cap : Option ℕ) (n : ℕ) :
    ∑ a ∈ range (n + 1), (if capOK cap a = true then
      (if 1 ≤ a then tailQ η ℓ a else 0) else 0) ≤ η * geo ℓ cap 1 := by
  have h : ∀ a, (if capOK cap a = true then (if 1 ≤ a then tailQ η ℓ a else 0) else 0) =
      η * (if capOK cap a = true then (if 1 ≤ a then (1 / (ℓ : ℚ)) ^ a else 0) else 0) := by
    intro a
    by_cases h1 : capOK cap a = true <;> by_cases h2 : 1 ≤ a <;> simp [h1, h2, tailQ] <;>
      first | omega | (rw [if_neg (by omega)]; field_simp)
  rw [sum_congr rfl fun a _ => h a, ← mul_sum]
  gcongr
  exact geo_sum_le' ℓ hℓ cap 1 n

/-- **The criterion.**  If `σ.ok`, no finite distinct covering with `5`-smooth moduli has all
its shapes allowed by `σ`. -/
theorem criterion (σ : Spec) (hσ : σ.ok = true) (S : CongruenceSystem)
    (hS : IsDistinctCovering S) (hsm : ∀ p ∈ S, IsSmooth235 p.2)
    (hall : ∀ p ∈ S, σ.allowed (shape p) = true) : False := by
  classical
  obtain ⟨hcov, hinj, -⟩ := hS
  simp only [Spec.ok, Bool.and_eq_true, decide_eq_true_eq] at hσ
  obtain ⟨⟨⟨⟨⟨hpi2, hpi3⟩, heta2⟩, heta3⟩, hδ⟩, hbound⟩ := hσ
  set A := max 4 (S.sup fun p => e2 p.2)
  set B := max 4 (S.sup fun p => e3 p.2)
  set C := max 4 (S.sup fun p => e5 p.2)
  have hA4 : 4 ≤ A := le_max_left _ _
  have hB4 : 4 ≤ B := le_max_left _ _
  have hC4 : 4 ≤ C := le_max_left _ _
  have hA : ∀ p ∈ S, e2 p.2 ≤ A := fun p hp =>
    le_trans (le_sup (f := fun p => e2 p.2) hp) (le_max_right _ _)
  have hB : ∀ p ∈ S, e3 p.2 ≤ B := fun p hp =>
    le_trans (le_sup (f := fun p => e3 p.2) hp) (le_max_right _ _)
  have hC : ∀ p ∈ S, e5 p.2 ≤ C := fun p hp =>
    le_trans (le_sup (f := fun p => e5 p.2) hp) (le_max_right _ _)
  have hη2pos : 0 < 1 - σ.pi2 := by linarith
  have hη3pos : 0 < 1 - σ.pi3 := by linarith
  have heta2' : 1 ≤ σ.eta2 * (1 - σ.pi2) := by
    rw [Spec.eta2, div_mul_cancel₀ _ hη2pos.ne']
  have heta3' : 1 ≤ σ.eta3 * (1 - σ.pi3) := by
    rw [Spec.eta3, div_mul_cancel₀ _ hη3pos.ne']
  have heta2nn : 0 ≤ σ.eta2 := by rw [Spec.eta2]; positivity
  have heta3nn : 0 ≤ σ.eta3 := by rw [Spec.eta3]; positivity
  have hsl := sum_shape_le σ S hinj hsm A B C hA hB hC hall
  have hbx := box_sum_eq σ A B C hA4 hB4 hC4
  -- the pure classes
  have hπ2 : ∑ p ∈ S.filter (fun p => e3 p.2 = 0 ∧ e5 p.2 = 0), (1 / 2 : ℚ) ^ e2 p.2 ≤ σ.pi2 := by
    have h1 := hsl (fun s => s.2.1 = 0 ∧ s.2.2 = 0) (fun s => (1 / 2 : ℚ) ^ s.1)
      (fun _ => by positivity)
    have h2 := hbx (fun a => (1 / 2 : ℚ) ^ a) (fun b => if b = 0 then 1 else 0)
      (fun c => if c = 0 then 1 else 0)
    rw [sum_cap_indicator_zero, sum_cap_indicator_zero, mul_one, mul_one] at h2
    have h3 := geo_sum_le' 2 le_rfl σ.cA 0 A
    simp only [zero_le, if_true, Nat.cast_ofNat] at h3
    calc _ ≤ _ := h1
      _ = _ := (sum_congr rfl fun s _ => by
        by_cases ha : σ.allowed s = true <;> by_cases hb : s.2.1 = 0 <;>
          by_cases hc : s.2.2 = 0 <;> simp [ha, hb, hc]).trans h2
      _ ≤ σ.pi2 := by
       rw [Spec.pi2]
       exact sub_le_sub h3 (le_of_eq (sum_congr rfl fun s _ => by
        by_cases hb : s.2.1 = 0 <;> by_cases hc : s.2.2 = 0 <;> simp [hb, hc]))
  have hπ3 : ∑ p ∈ S.filter (fun p => e2 p.2 = 0 ∧ e5 p.2 = 0), (1 / 3 : ℚ) ^ e3 p.2 ≤ σ.pi3 := by
    have h1 := hsl (fun s => s.1 = 0 ∧ s.2.2 = 0) (fun s => (1 / 3 : ℚ) ^ s.2.1)
      (fun _ => by positivity)
    have h2 := hbx (fun a => if a = 0 then 1 else 0) (fun b => (1 / 3 : ℚ) ^ b)
      (fun c => if c = 0 then 1 else 0)
    rw [sum_cap_indicator_zero, sum_cap_indicator_zero, one_mul, mul_one] at h2
    have h3 := geo_sum_le' 3 (by norm_num) σ.cB 0 B
    simp only [zero_le, if_true, Nat.cast_ofNat] at h3
    calc _ ≤ _ := h1
      _ = _ := (sum_congr rfl fun s _ => by
        by_cases ha : σ.allowed s = true <;> by_cases hb : s.1 = 0 <;>
          by_cases hc : s.2.2 = 0 <;> simp [ha, hb, hc]).trans h2
      _ ≤ σ.pi3 := by
       rw [Spec.pi3]
       exact sub_le_sub h3 (le_of_eq (sum_congr rfl fun s _ => by
        by_cases hb : s.1 = 0 <;> by_cases hc : s.2.2 = 0 <;> simp [hb, hc]))
  have hcore := core_criterion S hcov hsm A B C hA hB hC σ.eta2 σ.eta3 σ.pi2 σ.pi3 σ.δ hπ2 hπ3
    hpi2 hpi3 heta2' heta3' heta2 heta3 hδ
  have hl2 : ∀ N t, 0 ≤ lawQ σ.eta2 2 N t := lawQ_nonneg heta2nn (by norm_num) (by push_cast; linarith)
  have hl3 : ∀ N t, 0 ≤ lawQ σ.eta3 3 N t := lawQ_nonneg heta3nn (by norm_num) (by push_cast; linarith)
  -- the mixed classes
  have hLm : ∑ p ∈ S.filter (fun p => e5 p.2 = 0 ∧ 1 ≤ e2 p.2 ∧ 1 ≤ e3 p.2),
      tailQ σ.eta2 2 (e2 p.2) * tailQ σ.eta3 3 (e3 p.2) ≤ σ.Lm := by
    have h1 := hsl (fun s => s.2.2 = 0 ∧ 1 ≤ s.1 ∧ 1 ≤ s.2.1)
      (fun s => tailQ σ.eta2 2 s.1 * tailQ σ.eta3 3 s.2.1)
      (fun _ => mul_nonneg (tailQ_nonneg heta2nn _ _) (tailQ_nonneg heta3nn _ _))
    have h2 := hbx (fun a => if 1 ≤ a then tailQ σ.eta2 2 a else 0)
      (fun b => if 1 ≤ b then tailQ σ.eta3 3 b else 0) (fun c => if c = 0 then 1 else 0)
    rw [sum_cap_indicator_zero, mul_one] at h2
    have h3 := tail_sum_pos_le heta2nn 2 le_rfl σ.cA A
    have h4 := tail_sum_pos_le heta3nn 3 (by norm_num) σ.cB B
    have h3' : 0 ≤ ∑ a ∈ range (A + 1), (if capOK σ.cA a = true then
        (if 1 ≤ a then tailQ σ.eta2 2 a else 0) else 0) :=
      sum_nonneg fun a _ => by
        split_ifs <;> first | exact le_rfl | exact tailQ_nonneg heta2nn _ _
    have h4' : 0 ≤ ∑ b ∈ range (B + 1), (if capOK σ.cB b = true then
        (if 1 ≤ b then tailQ σ.eta3 3 b else 0) else 0) :=
      sum_nonneg fun b _ => by
        split_ifs <;> first | exact le_rfl | exact tailQ_nonneg heta3nn _ _
    calc _ ≤ _ := h1
      _ = _ := (sum_congr rfl fun s _ => by
          by_cases ha : σ.allowed s = true <;> by_cases hc : s.2.2 = 0 <;>
            by_cases h1 : 1 ≤ s.1 <;> by_cases h2 : 1 ≤ s.2.1 <;> simp [ha, hc, h1, h2]).trans h2
      _ ≤ σ.Lm := by
        rw [Spec.Lm]
        refine sub_le_sub ?_ (le_of_eq (sum_congr rfl fun s _ => by
          by_cases hc : s.2.2 = 0 <;> by_cases h1 : 1 ≤ s.1 <;> by_cases h2 : 1 ≤ s.2.1 <;>
            simp [hc, h1, h2]))
        exact mul_le_mul h3 h4 h4' (h3'.trans h3)
  -- the Kraft part
  set Gb : ℕ → ℕ → ℚ := fun t₂ t₃ => ∑ s ∈ shapeBox A B C,
    if σ.allowed s = true ∧ 1 ≤ s.2.2 then
      (if s.1 ≤ t₂ ∧ s.2.1 ≤ t₃ then (1 / 5 : ℚ) ^ s.2.2 else 0) else 0 with hGb
  have hGS : ∀ t₂ t₃, GS S t₂ t₃ ≤ Gb t₂ t₃ := fun t₂ t₃ =>
    hsl (fun s => 1 ≤ s.2.2) (fun s => if s.1 ≤ t₂ ∧ s.2.1 ≤ t₃ then (1 / 5 : ℚ) ^ s.2.2 else 0)
      (fun _ => by split_ifs <;> positivity)
  have hmax : ∀ g : ℚ, max (g - σ.δ) 0 = g - σ.δ + max (σ.δ - g) 0 := by
    intro g
    rcases le_total g σ.δ with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hll : ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
      lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ = 1 := by
    rw [← sum_mul_sum, sum_lawQ, sum_lawQ, one_mul]
  have hE1 : ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
        lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ * max (GS S t₂ t₃ - σ.δ) 0 ≤
      ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
        lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ * Gb t₂ t₃ - σ.δ +
      ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
        lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ * max (σ.δ - Gb t₂ t₃) 0 := by
    calc _ ≤ ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
          lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ * max (Gb t₂ t₃ - σ.δ) 0 :=
          sum_le_sum fun t₂ _ => sum_le_sum fun t₃ _ => mul_le_mul_of_nonneg_left
            (max_le_max (by linarith [hGS t₂ t₃]) le_rfl) (mul_nonneg (hl2 _ _) (hl3 _ _))
      _ = _ := by
          simp_rw [hmax, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hll,
            one_mul]
  -- `E G`
  have hEG : ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
      lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ * Gb t₂ t₃ ≤ σ.EG := by
    have hlaw : ∀ s ∈ shapeBox A B C, ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
        lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ *
          (if σ.allowed s = true ∧ 1 ≤ s.2.2 then
            (if s.1 ≤ t₂ ∧ s.2.1 ≤ t₃ then (1 / 5 : ℚ) ^ s.2.2 else 0) else 0) =
        if σ.allowed s = true then
          tailQ σ.eta2 2 s.1 * tailQ σ.eta3 3 s.2.1 * (if 1 ≤ s.2.2 then (1 / 5 : ℚ) ^ s.2.2 else 0)
        else 0 := by
      intro s hs
      simp only [shapeBox, mem_product, mem_range] at hs
      by_cases ha : σ.allowed s = true <;> by_cases hc : 1 ≤ s.2.2 <;> simp only [ha, hc,
        true_and, and_true, and_false, if_false, if_true, mul_zero, sum_const_zero,
        Bool.false_eq_true, Bool.not_eq_true, false_and]
      rw [← sum_lawQ_ge σ.eta2 2 A s.1 (by omega), ← sum_lawQ_ge σ.eta3 3 B s.2.1 (by omega),
        sum_filter, sum_filter, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun t₂ _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun t₃ _ => ?_
      by_cases h2 : s.1 ≤ t₂ <;> by_cases h3 : s.2.1 ≤ t₃ <;> simp [h2, h3]
    have h2 := hbx (tailQ σ.eta2 2) (tailQ σ.eta3 3) (fun c => if 1 ≤ c then (1 / 5 : ℚ) ^ c else 0)
    have h3 := tail_sum_le heta2nn 2 le_rfl σ.cA A
    have h4 := tail_sum_le heta3nn 3 (by norm_num) σ.cB B
    have h5 := geo_sum_le' 5 (by norm_num) σ.cC 1 C
    simp only [Nat.cast_ofNat] at h5
    have h3' : 0 ≤ ∑ a ∈ range (A + 1), (if capOK σ.cA a = true then tailQ σ.eta2 2 a else 0) :=
      sum_nonneg fun a _ => by split_ifs <;> first | exact le_rfl | exact tailQ_nonneg heta2nn _ _
    have h4' : 0 ≤ ∑ b ∈ range (B + 1), (if capOK σ.cB b = true then tailQ σ.eta3 3 b else 0) :=
      sum_nonneg fun b _ => by split_ifs <;> first | exact le_rfl | exact tailQ_nonneg heta3nn _ _
    have h5' : 0 ≤ ∑ c ∈ range (C + 1), (if capOK σ.cC c = true then
        (if 1 ≤ c then (1 / 5 : ℚ) ^ c else 0) else 0) :=
      sum_nonneg fun c _ => by split_ifs <;> first | exact le_rfl | positivity
    calc _ = ∑ s ∈ shapeBox A B C, ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
          lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ *
            (if σ.allowed s = true ∧ 1 ≤ s.2.2 then
              (if s.1 ≤ t₂ ∧ s.2.1 ≤ t₃ then (1 / 5 : ℚ) ^ s.2.2 else 0) else 0) := by
          simp only [hGb, mul_sum]
          rw [sum_congr rfl fun t₂ _ => sum_comm, sum_comm]
      _ = _ := (sum_congr rfl hlaw).trans h2
      _ ≤ σ.EG := by
          rw [Spec.EG]
          refine sub_le_sub ?_ (le_of_eq (sum_congr rfl fun s _ => by
            by_cases hc : 1 ≤ s.2.2 <;> simp [hc]; ring))
          exact mul_le_mul (mul_le_mul h3 h4 h4' (h3'.trans h3)) h5 h5'
            (mul_nonneg (h3'.trans h3) (h4'.trans h4))
  -- `E (δ − G)₊`
  have hneg : ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
      lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ * max (σ.δ - Gb t₂ t₃) 0 ≤ σ.Eneg := by
    have hG4 : ∀ t₂ t₃, σ.G4 (min t₂ 4) (min t₃ 4) ≤ Gb t₂ t₃ := by
      intro t₂ t₃
      rw [Spec.G4]
      calc _ ≤ ∑ s ∈ shapeBox A B C, (if σ.allowed s = true ∧ 1 ≤ s.2.2 ∧ s.1 ≤ min t₂ 4 ∧
            s.2.1 ≤ min t₃ 4 then (1 / 5 : ℚ) ^ s.2.2 else 0) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro s hs
              simp only [shapeBox, mem_product, mem_range] at hs ⊢
              omega
            · intro _ _ _; split_ifs <;> positivity
        _ ≤ _ := sum_le_sum fun s _ => by
            by_cases h1 : (σ.allowed s = true ∧ 1 ≤ s.2.2 ∧ s.1 ≤ min t₂ 4 ∧ s.2.1 ≤ min t₃ 4)
            · obtain ⟨ha, hc, h2, h3⟩ := h1
              rw [if_pos ⟨ha, hc, h2, h3⟩, if_pos ⟨ha, hc⟩, if_pos ⟨by omega, by omega⟩]
            · rw [if_neg h1]; split_ifs <;> positivity
    calc _ ≤ ∑ t₂ ∈ range (A + 1), ∑ t₃ ∈ range (B + 1),
          lawQ σ.eta2 2 A t₂ * lawQ σ.eta3 3 B t₃ *
            max (σ.δ - σ.G4 (min t₂ 4) (min t₃ 4)) 0 :=
          sum_le_sum fun t₂ _ => sum_le_sum fun t₃ _ => mul_le_mul_of_nonneg_left
            (max_le_max (by linarith [hG4 t₂ t₃]) le_rfl) (mul_nonneg (hl2 _ _) (hl3 _ _))
      _ = ∑ t₂ ∈ range (A + 1), lawQ σ.eta2 2 A t₂ * ∑ t₃ ∈ range (B + 1),
          lawQ σ.eta3 3 B t₃ * max (σ.δ - σ.G4 (min t₂ 4) (min t₃ 4)) 0 := by
          simp_rw [mul_sum, mul_assoc]
      _ = ∑ t₂ ∈ range (A + 1), lawQ σ.eta2 2 A t₂ * ∑ u₃ ∈ range 5,
          lawQ σ.eta3 3 4 u₃ * max (σ.δ - σ.G4 (min t₂ 4) u₃) 0 := by
          refine sum_congr rfl fun t₂ _ => ?_
          rw [sum_lawQ_min σ.eta3 3 4 B hB4 (fun u => max (σ.δ - σ.G4 (min t₂ 4) u) 0)]
      _ = ∑ u₂ ∈ range 5, lawQ σ.eta2 2 4 u₂ * ∑ u₃ ∈ range 5,
          lawQ σ.eta3 3 4 u₃ * max (σ.δ - σ.G4 u₂ u₃) 0 :=
          sum_lawQ_min σ.eta2 2 4 A hA4 (fun u => ∑ u₃ ∈ range 5,
            lawQ σ.eta3 3 4 u₃ * max (σ.δ - σ.G4 u u₃) 0)
      _ = σ.Eneg := by
          rw [Spec.Eneg]; simp_rw [mul_sum, mul_assoc]
  -- assemble
  have hδ' : 0 < 1 - σ.δ := by linarith
  have hfin : 1 ≤ σ.bound := by
    rw [Spec.bound]
    refine hcore.trans (add_le_add hLm (div_le_div_of_nonneg_right ?_ hδ'.le))
    linarith [hE1, hEG, hneg]
  linarith

end LeanFormalizations.CoveringSmooth235
