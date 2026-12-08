/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2
import LeanFormalizations.Combinatorics.CoveringSmooth235.Witness111

/-!
# Known-answer control for HKLT Problem 2: the cap `3^2` is what the proof uses

`hklt_problem2` (`Problem2Potential.lean`) says no distinct covering with all moduli
`2^i 3^j 5^k ≥ 6` has lcm dividing `2^a 3^2 5`.  This file checks in the kernel that the hypothesis
is satisfiable one step away: HKLT Theorem 1.8(viii) (arXiv 2605.18644v1, proof on p. 10) builds a
distinct covering with least modulus `6` and `L = 2^6 3^3 5 = 8640`.  So the theorem is not vacuous
(`IsSmoothCovering 6` is inhabited at nearby caps), and raising the `3`-cap from `2` to `3` breaks it
already at `a = 6`.

Transcription (`scripts/covering-smooth235/p2/gen_control.js`, residue form by CRT): HKLT's digit
notation `(bits|tdig|f)` is least-significant-digit first.  One misprint: the modulus-`320`
congruence is printed `(11110|∗|4)` (five bits, modulus `160`, which is used elsewhere); the six-bit
`(111110|∗|4)` is the one that completes the covering.  The 48 congruences below are checked here,
so the misprint reading does not need to be trusted.
-/

namespace LeanFormalizations.CoveringSmooth235

/-- HKLT Thm 1.8(viii)'s 48 congruences `x ≡ r (mod 2^a 3^b 5^c)` as `(r, a, b, c)`. -/
def w188 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (3, 3, 0, 0), (7, 4, 0, 0), (15, 5, 0, 0), (63, 6, 0, 0), (2, 1, 1, 0), (5, 2, 1, 0),
  (13, 3, 1, 0), (25, 4, 1, 0), (49, 5, 1, 0), (95, 6, 1, 0), (6, 0, 2, 0), (12, 1, 2, 0),
  (21, 2, 2, 0), (45, 3, 2, 0), (9, 4, 2, 0), (81, 5, 2, 0), (543, 6, 2, 0), (18, 0, 3, 0),
  (36, 1, 3, 0), (54, 2, 3, 0), (108, 3, 3, 0), (81, 4, 3, 0), (225, 5, 3, 0), (927, 6, 3, 0),
  (4, 1, 0, 1), (8, 2, 0, 1), (32, 3, 0, 1), (33, 4, 0, 1), (129, 5, 0, 1), (159, 6, 0, 1),
  (10, 0, 1, 1), (16, 1, 1, 1), (58, 2, 1, 1), (1, 3, 1, 1), (97, 4, 1, 1), (223, 5, 1, 1),
  (31, 6, 1, 1), (7, 0, 2, 1), (22, 1, 2, 1), (82, 2, 2, 1), (172, 3, 2, 1), (607, 5, 2, 1),
  (1567, 6, 2, 1), (0, 0, 3, 1), (216, 3, 3, 1), (351, 4, 3, 1), (3807, 5, 3, 1), (7263, 6, 3, 1)]

/-- The witness as `(residue, modulus)` pairs. -/
def l188 : List (ℕ × ℕ) := w188.map fun w => (w.1, 2 ^ w.2.1 * 3 ^ w.2.2.1 * 5 ^ w.2.2.2)

/-- The witness as a congruence system. -/
def S188 : CongruenceSystem := (l188.map fun q => ((q.1 : ℤ), q.2)).toFinset

theorem l188_ok : ∀ q ∈ l188, 1 ≤ q.2 ∧ q.2 ∣ 8640 ∧ q.1 < q.2 ∧ 6 ≤ q.2 := by
  have : l188.all (fun q => decide (1 ≤ q.2 ∧ q.2 ∣ 8640 ∧ q.1 < q.2 ∧ 6 ≤ q.2)) = true := by
    decide +kernel
  intro q hq
  simpa using List.all_eq_true.1 this q hq

theorem l188_nodup : (l188.map Prod.snd).Nodup := by decide +kernel

theorem covMask_l188 : covMask 8640 l188 = 2 ^ 8640 - 1 := by decide +kernel

theorem mem_S188 {p : ℤ × ℕ} : p ∈ S188 ↔ ∃ q ∈ l188, ((q.1 : ℤ), q.2) = p := by
  simp [S188]

theorem S188_isCovering : IsCovering S188 := by
  intro n
  have hL : (0 : ℤ) < 8640 := by norm_num
  set k := (n % 8640).toNat with hk
  have hk' : (k : ℤ) = n % 8640 := Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne')
  have hkL : k < 8640 := by
    have := Int.emod_lt_of_pos n hL; omega
  obtain ⟨q, hq, hmod⟩ := covers_of_covMask l188
    (fun q hq => ⟨(l188_ok q hq).1, (l188_ok q hq).2.1, (l188_ok q hq).2.2.1⟩) covMask_l188 k hkL
  refine ⟨((q.1 : ℤ), q.2), mem_S188.2 ⟨q, hq, rfl⟩, ?_⟩
  have hdL : (q.2 : ℤ) ∣ 8640 := by exact_mod_cast (l188_ok q hq).2.1
  have h1 : n ≡ k [ZMOD 8640] := by rw [hk']; exact (Int.mod_modEq n 8640).symm
  have h2 : (k : ℤ) ≡ q.1 [ZMOD q.2] := by
    rw [← hmod]; exact_mod_cast (Int.natCast_mod k q.2 ▸ (Int.mod_modEq (k : ℤ) q.2).symm)
  exact (Int.ModEq.of_dvd hdL h1).trans h2

theorem S188_smoothCovering : IsSmoothCovering 6 S188 := by
  refine ⟨⟨S188_isCovering, ?_, ?_⟩, ?_⟩
  · intro p hp p' hp' h
    obtain ⟨q, hq, rfl⟩ := mem_S188.1 hp
    obtain ⟨q', hq', rfl⟩ := mem_S188.1 hp'
    simp only at h
    have := List.inj_on_of_nodup_map l188_nodup hq hq' h
    rw [this]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_S188.1 hp
    have := (l188_ok q hq).2.2.2; simp only; omega
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_S188.1 hp
    refine ⟨(l188_ok q hq).2.2.2, ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨w.2.1, w.2.2.1, w.2.2.2, rfl⟩

theorem lcm_S188 : lcmModuli S188 = 2 ^ 6 * 3 ^ 3 * 5 := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_S188.1 hp
    exact (l188_ok q hq).2.1
  · have h64 : (64 : ℕ) ∣ lcmModuli S188 :=
      Finset.dvd_lcm (s := S188) (f := Prod.snd) (b := ((63 : ℤ), 64)) (by
        rw [mem_S188]; exact ⟨(63, 64), by decide +kernel, rfl⟩)
    have h27 : (27 : ℕ) ∣ lcmModuli S188 :=
      Finset.dvd_lcm (s := S188) (f := Prod.snd) (b := ((18 : ℤ), 27)) (by
        rw [mem_S188]; exact ⟨(18, 27), by decide +kernel, rfl⟩)
    have h5 : (10 : ℕ) ∣ lcmModuli S188 :=
      Finset.dvd_lcm (s := S188) (f := Prod.snd) (b := ((4 : ℤ), 10)) (by
        rw [mem_S188]; exact ⟨(4, 10), by decide +kernel, rfl⟩)
    have h5' : (5 : ℕ) ∣ lcmModuli S188 := (by norm_num : (5 : ℕ) ∣ 10).trans h5
    have h1 : 64 * 27 ∣ lcmModuli S188 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h64 h27
    have h2 : 64 * 27 * 5 ∣ lcmModuli S188 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h5'
    norm_num at h2 ⊢; exact h2

/-- **HKLT Theorem 1.8(viii), kernel-checked.**  A distinct covering system with all moduli
`2^i 3^j 5^k ≥ 6` and lcm `2^6 3^3 5 = 8640` exists. -/
@[blueprint (title := "HKLT Thm 1.8(viii): a least-modulus-6 covering with lcm 2^6 3^3 5")]
theorem hklt_thm_1_8_viii :
    ∃ S : CongruenceSystem, IsSmoothCovering 6 S ∧ lcmModuli S = 2 ^ 6 * 3 ^ 3 * 5 :=
  ⟨S188, S188_smoothCovering, lcm_S188⟩

/-- **Control for `hklt_problem2`: the cap `3^2` is sharp.**  The analogue of `HKLTProblem2At 6`
with `3^3` in place of `3^2` is false.  So `hklt_problem2` is not a statement about an empty
hypothesis, and its proof must (and does) use the cap on the `3`-exponent. -/
@[blueprint (title := "Problem 2 control: with 3^3 allowed, a least-modulus-6 covering exists at a = 6")]
theorem problem2_three_cap_sharp :
    ¬ ∀ S : CongruenceSystem, IsSmoothCovering 6 S → ¬ lcmModuli S ∣ 2 ^ 6 * 3 ^ 3 * 5 := by
  intro h
  obtain ⟨S, hS, hL⟩ := hklt_thm_1_8_viii
  exact h S hS (hL ▸ dvd_rfl)

end LeanFormalizations.CoveringSmooth235
