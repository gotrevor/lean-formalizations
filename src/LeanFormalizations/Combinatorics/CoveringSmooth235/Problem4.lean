/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Witness111
import Architect

/-!
# HKLT Problem 4: Theorem 1.9 fails without the condition `L = 2^a 3^b 5^c`

HKLT (arXiv 2605.18644v1), Theorem 1.9: if `m₁, …, mₙ` are distinct integers `> 1` with
`lcm = 2^a 3^b 5^c`, then any system of congruences, one modulo each `mᵢ`, covers a set of density at
most
`Σ 1/mᵢ − Σ_{(mᵢ,mⱼ)=1} 1/(mᵢmⱼ) + Σ_{(mᵢ,mⱼ)=(mⱼ,mₖ)=(mₖ,mᵢ)=1} 1/(mᵢmⱼmₖ)`;
"in particular, if the above upper bound is less than 1, then C does not cover the integers".
Problem 4: "Determine whether Theorem 1.9 holds without the condition `L = 2^a 3^b 5^c`.  If not,
find less restrictive conditions for the theorem to hold."  (HKLT: it holds for `n = 3`, and the
proof works for any three primes.)

**Answer to the first question: no** (`hklt_problem4_negative`, `not_thm19General`).

Mechanism (`hkltBound_two_groups`).  Split the moduli into two groups `X`, `Y` such that moduli in
the same group are never coprime and moduli in different groups always are.  Then no three moduli
are pairwise coprime, the coprime pairs are exactly the cross pairs, and the bound is
`S_X + S_Y − S_X S_Y = 1 − (S_X − 1)(S_Y − 1)` with `S_G = Σ_{m ∈ G} 1/m`.  If both groups are
oversubscribed (`S_X, S_Y > 1`) the bound is `< 1`; if moreover `X` alone covers `ℤ`, the system covers
and the bound is wrong.  Under `L = 2^a 3^b 5^c` this cannot happen: a group of pairwise non-coprime
moduli avoiding one of the three primes cannot be oversubscribed together with a disjoint one.

The witness (`scripts/covering-smooth235/p4/build_cex.py`): `X` = the odd lift
`{0 mod 2} ∪ {2r+1 mod 2m}` of an 11-class covering with distinct moduli `2^a 5^c` (found by
randomized greedy, `p4/greedy25.js`), so `X` has 12 even moduli dividing `320`, covers `ℤ`, and
`S_X = 189/160`; `Y` = the classes `0 mod m` for the 136 multiples `m ≤ 1017` of `3` prime to `10`,
`S_Y > 1`.  Bound `≈ 1 − 4.0·10⁻⁵`.
-/

namespace LeanFormalizations.CoveringSmooth235.Problem4

open Finset

/-- The coprime pairs of `M`, each unordered pair once. -/
def copPairs (M : Finset ℕ) : Finset (ℕ × ℕ) :=
  (M ×ˢ M).filter fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2

/-- The pairwise coprime triples of `M`, each unordered triple once. -/
def copTriples (M : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (M ×ˢ M ×ˢ M).filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    Nat.Coprime t.1 t.2.1 ∧ Nat.Coprime t.1 t.2.2 ∧ Nat.Coprime t.2.1 t.2.2

/-- **HKLT's Theorem 1.9 bound** for the set of moduli `M`. -/
def hkltBound (M : Finset ℕ) : ℚ :=
  (∑ m ∈ M, (1 : ℚ) / m) - (∑ p ∈ copPairs M, (1 : ℚ) / (p.1 * p.2)) +
    ∑ t ∈ copTriples M, (1 : ℚ) / (t.1 * t.2.1 * t.2.2)

open Classical in
/-- The density of the integers covered by a finite system: the covered fraction of one period
`[0, lcm)`. -/
noncomputable def coveredDensity (S : CongruenceSystem) : ℚ :=
  (((Finset.range (lcmModuli S)).filter fun x : ℕ => ∃ p ∈ S, (x : ℤ) ≡ p.1 [ZMOD (p.2 : ℤ)]).card : ℚ) /
    lcmModuli S

/-- **HKLT Theorem 1.9 with the condition `L = 2^a 3^b 5^c` dropped** (the first question of
Problem 4): for every system with distinct moduli `> 1`, the covered density is at most the bound.
Refuted: `not_thm19General`. -/
def Thm19General : Prop :=
  ∀ S : CongruenceSystem, Set.InjOn Prod.snd (S : Set (ℤ × ℕ)) → (∀ p ∈ S, 1 < p.2) →
    coveredDensity S ≤ hkltBound (S.image Prod.snd)

/-! ## A covering has covered density `1` -/

theorem lcmModuli_pos {S : CongruenceSystem} (h : ∀ p ∈ S, 1 < p.2) : 0 < lcmModuli S := by
  rw [Nat.pos_iff_ne_zero, lcmModuli, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨p, hp, h0⟩
  have := h p hp; omega

theorem coveredDensity_eq_one {S : CongruenceSystem} (hS : IsCovering S) (h : ∀ p ∈ S, 1 < p.2) :
    coveredDensity S = 1 := by
  classical
  have hL := lcmModuli_pos h
  unfold coveredDensity
  have hfil : ∀ x ∈ Finset.range (lcmModuli S), ∃ p ∈ S, ((x : ℕ) : ℤ) ≡ p.1 [ZMOD (p.2 : ℤ)] :=
    fun x _ => hS x
  simp only [Finset.filter_true_of_mem hfil, Finset.card_range]
  have : (lcmModuli S : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

/-! ## The two-group identity -/

/-- **Two-group identity.**  If the moduli split into two disjoint groups, never coprime inside a
group and always coprime across, then HKLT's bound is `S_X + S_Y − S_X S_Y`. -/
theorem hkltBound_two_groups (X Y : Finset ℕ) (hXY : Disjoint X Y)
    (hX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ Nat.Coprime a b)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬ Nat.Coprime a b)
    (hC : ∀ a ∈ X, ∀ b ∈ Y, Nat.Coprime a b) :
    hkltBound (X ∪ Y) = (∑ m ∈ X, (1 : ℚ) / m) + (∑ m ∈ Y, (1 : ℚ) / m) -
      (∑ m ∈ X, (1 : ℚ) / m) * (∑ m ∈ Y, (1 : ℚ) / m) := by
  have hne : ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := fun a ha b hb hab =>
    Finset.disjoint_left.1 hXY ha (hab ▸ hb)
  -- no pairwise coprime triple
  have hT : copTriples (X ∪ Y) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b, c⟩ ht
    simp only [copTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_union] at ht
    obtain ⟨⟨ha, hb, hc⟩, hab, hbc, cab, cac, cbc⟩ := ht
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact hX a ha b hb (by omega) cab
    · exact hX a ha b hb (by omega) cab
    · exact hX a ha c hc (by omega) cac
    · exact hY b hb c hc (by omega) cbc
    · exact hX b hb c hc (by omega) cbc
    · exact hY a ha c hc (by omega) cac
    · exact hY a ha b hb (by omega) cab
    · exact hY a ha b hb (by omega) cab
  -- the coprime pairs are the cross pairs
  have hP : copPairs (X ∪ Y) =
      ((X ×ˢ Y).filter fun p => p.1 < p.2) ∪ ((Y ×ˢ X).filter fun p => p.1 < p.2) := by
    ext ⟨a, b⟩
    simp only [copPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, cab⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd cab (hX a ha b hb (by omega))
      · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hab⟩
      · exact absurd cab (hY a ha b hb (by omega))
    · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨⟨ha, hb⟩, hab⟩)
      · exact ⟨⟨Or.inl ha, Or.inr hb⟩, hab, hC a ha b hb⟩
      · exact ⟨⟨Or.inr ha, Or.inl hb⟩, hab, (hC b hb a ha).symm⟩
  have hdisj : Disjoint ((X ×ˢ Y).filter fun p => p.1 < p.2) ((Y ×ˢ X).filter fun p => p.1 < p.2) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.1 hXY h1.1.1 h2.1.1
  -- swap the second half into `X × Y`
  have hswap : (∑ p ∈ (Y ×ˢ X).filter (fun p => p.1 < p.2), (1 : ℚ) / (p.1 * p.2)) =
      ∑ p ∈ (X ×ˢ Y).filter (fun p => ¬ p.1 < p.2), (1 : ℚ) / (p.1 * p.2) := by
    refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, by omega⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk] at h ⊢
      refine ⟨⟨h.1.2, h.1.1⟩, ?_⟩
      have := hne a h.1.1 b h.1.2
      omega
    · intro p _; rfl
    · intro p _; rfl
    · rintro ⟨a, b⟩ _
      simp only [Prod.swap_prod_mk]; ring
  have hpairs : (∑ p ∈ copPairs (X ∪ Y), (1 : ℚ) / (p.1 * p.2)) =
      (∑ m ∈ X, (1 : ℚ) / m) * (∑ m ∈ Y, (1 : ℚ) / m) := by
    rw [hP, Finset.sum_union hdisj, hswap, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [one_div_mul_one_div]
  unfold hkltBound
  rw [hT, Finset.sum_empty, add_zero, hpairs, Finset.sum_union hXY]

/-- If both groups are oversubscribed, the two-group bound is `< 1`. -/
theorem hkltBound_two_groups_lt_one (X Y : Finset ℕ) (hXY : Disjoint X Y)
    (hX : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ Nat.Coprime a b)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ¬ Nat.Coprime a b)
    (hC : ∀ a ∈ X, ∀ b ∈ Y, Nat.Coprime a b)
    (hSX : 1 < ∑ m ∈ X, (1 : ℚ) / m) (hSY : 1 < ∑ m ∈ Y, (1 : ℚ) / m) :
    hkltBound (X ∪ Y) < 1 := by
  rw [hkltBound_two_groups X Y hXY hX hY hC]
  nlinarith [mul_pos (sub_pos.2 hSX) (sub_pos.2 hSY)]

/-! ## The witness -/

/-- `X`: the odd lift of an 11-class covering with distinct moduli `2^a 5^c` (all moduli even,
dividing `320`), as `(residue, modulus)`. -/
def cexX : List (ℕ × ℕ) :=
  [(0, 2), (1, 4), (7, 8), (1, 10), (11, 16), (3, 20), (3, 32), (35, 40), (51, 64), (67, 80),
    (19, 160), (267, 320)]

/-- `Y`: the multiples of `3` prime to `10`, up to `1017` (136 moduli). -/
def cexY : Finset ℕ := (Finset.range 1018).filter fun m => 3 ∣ m ∧ Nat.Coprime m 10

/-- The moduli of `X`. -/
def cexMX : Finset ℕ := (cexX.map Prod.snd).toFinset

/-- The counterexample: `X`, plus `0 mod m` for every `m ∈ Y`. -/
def cexS : CongruenceSystem :=
  (cexX.map fun q => ((q.1 : ℤ), q.2)).toFinset ∪ cexY.image fun m => ((0 : ℤ), m)

theorem cexX_ok : ∀ q ∈ cexX, 1 ≤ q.2 ∧ q.2 ∣ 320 ∧ q.1 < q.2 ∧ 2 ∣ q.2 := by
  have : cexX.all (fun q => decide (1 ≤ q.2 ∧ q.2 ∣ 320 ∧ q.1 < q.2 ∧ 2 ∣ q.2)) = true := by
    decide +kernel
  intro q hq
  simpa using List.all_eq_true.1 this q hq

theorem cexX_nodup : (cexX.map Prod.snd).Nodup := by decide +kernel

theorem covMask_cexX : covMask 320 cexX = 2 ^ 320 - 1 := by decide +kernel

theorem mem_cexY {m : ℕ} : m ∈ cexY ↔ m < 1018 ∧ 3 ∣ m ∧ Nat.Coprime m 10 := by
  simp [cexY]

theorem cexY_odd {m : ℕ} (hm : m ∈ cexY) : ¬ 2 ∣ m := by
  intro h2
  have h := (mem_cexY.1 hm).2.2
  have : 2 ∣ Nat.gcd m 10 := Nat.dvd_gcd h2 (by norm_num)
  rw [h] at this; omega

theorem cexY_gt_one {m : ℕ} (hm : m ∈ cexY) : 1 < m := by
  obtain ⟨-, h3, hc⟩ := mem_cexY.1 hm
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    · simp at hc
    · omega
  · omega

theorem mem_cexMX {m : ℕ} : m ∈ cexMX ↔ ∃ q ∈ cexX, q.2 = m := by
  simp [cexMX]

theorem cexS_X {p : ℤ × ℕ} : p ∈ (cexX.map fun q => ((q.1 : ℤ), q.2)).toFinset ↔
    ∃ q ∈ cexX, ((q.1 : ℤ), q.2) = p := by
  simp

theorem image_cexS : cexS.image Prod.snd = cexMX ∪ cexY := by
  ext m
  simp only [cexS, Finset.image_union, Finset.mem_union, Finset.mem_image, cexMX,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨p, ⟨q, hq, rfl⟩, rfl⟩ | ⟨p, ⟨k, hk, rfl⟩, rfl⟩)
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr hk
  · rintro (⟨q, hq, rfl⟩ | hm)
    · exact Or.inl ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨m, hm, rfl⟩, rfl⟩

theorem cexS_isCovering : IsCovering cexS := by
  intro n
  have hL : (0 : ℤ) < 320 := by norm_num
  set k := (n % 320).toNat with hk
  have hk' : (k : ℤ) = n % 320 := Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne')
  have hkL : k < 320 := by
    have := Int.emod_lt_of_pos n hL; omega
  obtain ⟨q, hq, hmod⟩ := covers_of_covMask cexX
    (fun q hq => ⟨(cexX_ok q hq).1, (cexX_ok q hq).2.1, (cexX_ok q hq).2.2.1⟩) covMask_cexX k hkL
  refine ⟨((q.1 : ℤ), q.2), Finset.mem_union_left _ (cexS_X.2 ⟨q, hq, rfl⟩), ?_⟩
  have hdL : (q.2 : ℤ) ∣ 320 := by exact_mod_cast (cexX_ok q hq).2.1
  have h1 : n ≡ k [ZMOD 320] := by rw [hk']; exact (Int.mod_modEq n 320).symm
  have h2 : (k : ℤ) ≡ q.1 [ZMOD q.2] := by
    rw [← hmod]; exact_mod_cast (Int.natCast_mod k q.2 ▸ (Int.mod_modEq (k : ℤ) q.2).symm)
  exact (Int.ModEq.of_dvd hdL h1).trans h2

theorem cexS_gt_one : ∀ p ∈ cexS, 1 < p.2 := by
  intro p hp
  rcases Finset.mem_union.1 hp with hp | hp
  · obtain ⟨q, hq, rfl⟩ := cexS_X.1 hp
    have := cexX_ok q hq
    have : q.2 ≠ 1 := by
      rintro h; have := this.2.2.2; rw [h] at this; omega
    simp only; omega
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    exact cexY_gt_one hm

theorem cexS_injOn : Set.InjOn Prod.snd (cexS : Set (ℤ × ℕ)) := by
  intro p hp p' hp' h
  rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hp' with hp' | hp'
  · obtain ⟨q, hq, rfl⟩ := cexS_X.1 hp
    obtain ⟨q', hq', rfl⟩ := cexS_X.1 hp'
    simp only at h
    rw [List.inj_on_of_nodup_map cexX_nodup hq hq' h]
  · obtain ⟨q, hq, rfl⟩ := cexS_X.1 hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp'
    simp only at h
    exact absurd (h ▸ (cexX_ok q hq).2.2.2) (cexY_odd hm)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q, hq, rfl⟩ := cexS_X.1 hp'
    simp only at h
    exact absurd (h ▸ (cexX_ok q hq).2.2.2) (cexY_odd hm)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hp'
    simp only at h; rw [h]

theorem cexS_distinct : IsDistinctCovering cexS :=
  ⟨cexS_isCovering, cexS_injOn, cexS_gt_one⟩

theorem sum_cexMX : (∑ m ∈ cexMX, (1 : ℚ) / m) = 189 / 160 := by decide +kernel

theorem one_lt_sum_cexY : 1 < ∑ m ∈ cexY, (1 : ℚ) / m := by decide +kernel

theorem cexMX_even {m : ℕ} (hm : m ∈ cexMX) : 2 ∣ m ∧ m ∣ 320 := by
  obtain ⟨q, hq, rfl⟩ := mem_cexMX.1 hm
  exact ⟨(cexX_ok q hq).2.2.2, (cexX_ok q hq).2.1⟩

/-- The counterexample's Theorem 1.9 bound is `< 1`. -/
theorem cexS_bound_lt_one : hkltBound (cexS.image Prod.snd) < 1 := by
  rw [image_cexS]
  refine hkltBound_two_groups_lt_one _ _ ?_ ?_ ?_ ?_ ?_ one_lt_sum_cexY
  · rw [Finset.disjoint_left]
    intro m hm hm'
    exact cexY_odd hm' (cexMX_even hm).1
  · intro a ha b hb _ hab
    have := Nat.dvd_gcd (cexMX_even ha).1 (cexMX_even hb).1
    rw [hab] at this; omega
  · intro a ha b hb _ hab
    have := Nat.dvd_gcd (mem_cexY.1 ha).2.1 (mem_cexY.1 hb).2.1
    rw [hab] at this; omega
  · intro a ha b hb
    have hb10 : Nat.Coprime b (10 ^ 6) := Nat.Coprime.pow_right 6 (mem_cexY.1 hb).2.2
    have : a ∣ 10 ^ 6 := (cexMX_even ha).2.trans (by norm_num)
    exact (Nat.Coprime.coprime_dvd_right this hb10).symm
  · rw [sum_cexMX]; norm_num

/-- **HKLT Problem 4, first question: Theorem 1.9 fails without `L = 2^a 3^b 5^c`.**  There is a
distinct covering system (148 congruences) whose Theorem-1.9 bound is `< 1`, so the "in particular"
clause ("if the bound is `< 1`, then `C` does not cover") is false in general.  Mechanism:
`hkltBound_two_groups`. -/
@[blueprint (title := "HKLT Problem 4: Theorem 1.9 fails without L = 2^a 3^b 5^c")]
theorem hklt_problem4_negative :
    ∃ S : CongruenceSystem, IsDistinctCovering S ∧ hkltBound (S.image Prod.snd) < 1 :=
  ⟨cexS, cexS_distinct, cexS_bound_lt_one⟩

/-- **Problem 4, density form.**  Theorem 1.9 with the condition dropped is false. -/
@[blueprint (title := "HKLT Problem 4: the general density bound of Theorem 1.9 is false")]
theorem not_thm19General : ¬ Thm19General := by
  intro h
  obtain ⟨S, ⟨hcov, hinj, hgt⟩, hB⟩ := hklt_problem4_negative
  have := h S hinj hgt
  rw [coveredDensity_eq_one hcov hgt] at this
  linarith

/-! ## Problem 4, second question: which conditions suffice (open) -/

/-- **Theorem 1.9 for lcms with at most `k` distinct prime factors.**  The second question of
Problem 4 asks for conditions weaker than `L = 2^a 3^b 5^c` under which Theorem 1.9 holds; this is the
prime-count family of candidates.  `k = 3` is HKLT's theorem (`HKLT2026Thm19ThreePrimes`, cited);
`k = 68` is false (`not_thm19UpToPrimes_68`).  The threshold is OPEN in `[3, 67]`.  Evidence: the
two-group mechanism needs two disjoint oversubscribed groups of pairwise non-coprime moduli, and a group
built on the prime `3` needs `Π p/(p−1) > 2` over its other primes, so it does not exist below about ten
primes; small systems (`p4/sa.js`, moduli dividing `N ≤ 9240`, up to 5 primes) show no violation. -/
def Thm19UpToPrimes (k : ℕ) : Prop :=
  ∀ S : CongruenceSystem, Set.InjOn Prod.snd (S : Set (ℤ × ℕ)) → (∀ p ∈ S, 1 < p.2) →
    (lcmModuli S).primeFactors.card ≤ k → coveredDensity S ≤ hkltBound (S.image Prod.snd)

/-- **HKLT Theorem 1.9, as stated with any three primes** (literature, cited, not proved here).
arXiv 2605.18644v1, Theorem 1.9 (`L = 2^a 3^b 5^c`) and §2 after Problem 4: "The proof of the theorem
also works if one replaces 2, 3, 5 in the LCM condition with any three distinct primes."  An lcm with at
most three prime factors is of the form `p^a q^b r^c`.  Faithful transcription of the paper's claim; the
step to check is the case analysis of its proof (§4, Cases 1-3), which this file does not re-derive. -/
def HKLT2026Thm19ThreePrimes : Prop := Thm19UpToPrimes 3

theorem lcmModuli_cexS_dvd : lcmModuli cexS ∣ 320 * ∏ m ∈ cexY, m := by
  apply Finset.lcm_dvd
  intro p hp
  rcases Finset.mem_union.1 hp with hp | hp
  · obtain ⟨q, hq, rfl⟩ := cexS_X.1 hp
    exact (cexX_ok q hq).2.1.trans (dvd_mul_right 320 _)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    exact (Finset.dvd_prod_of_mem (fun m : ℕ => m) hm).trans (dvd_mul_left _ _)

theorem primeFactors_cexS_subset :
    (lcmModuli cexS).primeFactors ⊆ (Finset.range 340).filter Nat.Prime := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpd, -⟩ := hp
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hpp⟩
  have hd := hpd.trans lcmModuli_cexS_dvd
  rcases (Nat.Prime.prime hpp).dvd_or_dvd hd with h | h
  · have := Nat.le_of_dvd (by norm_num) h; omega
  · obtain ⟨m, hm, hpm⟩ := (Nat.Prime.prime hpp).exists_mem_finset_dvd h
    obtain ⟨hm1, ⟨j, rfl⟩, -⟩ := mem_cexY.1 hm
    rcases (Nat.Prime.prime hpp).dvd_or_dvd hpm with h3 | hj
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; have := cexY_gt_one hm; omega
        · exact h0
      have := Nat.le_of_dvd hj0 hj; omega

theorem card_primes_lt_340 : ((Finset.range 340).filter Nat.Prime).card = 68 := by decide +kernel

/-- **Theorem 1.9 fails for lcms with 68 prime factors** (the counterexample's lcm is divisible by
every prime up to `337` and by no other). -/
theorem not_thm19UpToPrimes_68 : ¬ Thm19UpToPrimes 68 := by
  intro h
  obtain ⟨hcov, hinj, hgt⟩ := cexS_distinct
  have hcard : (lcmModuli cexS).primeFactors.card ≤ 68 :=
    card_primes_lt_340 ▸ Finset.card_le_card primeFactors_cexS_subset
  have := h cexS hinj hgt hcard
  rw [coveredDensity_eq_one hcov hgt] at this
  linarith [cexS_bound_lt_one]

end LeanFormalizations.CoveringSmooth235.Problem4
