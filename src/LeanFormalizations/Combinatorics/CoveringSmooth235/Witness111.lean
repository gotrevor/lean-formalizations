/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Basic

/-!
# HKLT Theorem 1.11: an explicit least-modulus-8 covering with lcm `2^8 3^3 5^2`

The witness is `scripts/covering-smooth235/cover_K8_8_3_2.json` (102 congruences, one per divisor
`≥ 8` of `L = 172800`).  The covering check is a kernel bignum computation: the class `r mod d`
is the `L`-bit mask `((2^L − 1)/(2^d − 1)) <<< r` (bits `r, r + d, …`), and the system covers
`ℤ/L` iff the OR of the masks is `2^L − 1`.  The kernel evaluates this with GMP-accelerated
`Nat` operations (`decide +kernel`, no `native_decide`); `testBit_mask` proves the masks right.
-/

namespace LeanFormalizations.CoveringSmooth235

open Finset

/-! ## Bit patterns of residue classes -/

/-- Bits `0, d, 2d, …, (n − 1)d`. -/
def geoBits (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ (n * d) + geoBits d n

theorem geoBits_lt {d : ℕ} (hd : 1 ≤ d) : ∀ n, geoBits d n < 2 ^ (n * d)
  | 0 => by simp [geoBits]
  | n + 1 => by
    have ih := geoBits_lt hd n
    simp only [geoBits]
    have h : 2 ^ (n * d) * 2 ≤ 2 ^ ((n + 1) * d) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega

theorem geoBits_mul {d : ℕ} (hd : 1 ≤ d) : ∀ n, (2 ^ d - 1) * geoBits d n + 1 = 2 ^ (n * d)
  | 0 => by simp [geoBits]
  | n + 1 => by
    have ih := geoBits_mul hd n
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [geoBits]
    rw [add_mul, one_mul, pow_add]
    zify [h1] at ih ⊢
    linear_combination ih

theorem div_eq_geoBits {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (2 ^ (n * d) - 1) / (2 ^ d - 1) = geoBits d n := by
  have h := geoBits_mul hd n
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hpos]

theorem testBit_geoBits {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∀ n, (geoBits d n).testBit k = decide (k < n * d ∧ k % d = 0)
  | 0 => by simp [geoBits]
  | n + 1 => by
    have ih := testBit_geoBits hd k n
    simp only [geoBits]
    rcases lt_trichotomy k (n * d) with hk | hk | hk
    · rw [Nat.testBit_two_pow_add_gt hk, ih]
      have : k < (n + 1) * d := by nlinarith
      simp [hk, this]
    · subst hk
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (geoBits_lt hd n)]
      have : n * d < (n + 1) * d := by nlinarith
      simp [this, Nat.mul_mod_left]
    · have hlt : 2 ^ (n * d) + geoBits d n < 2 ^ k := by
        have h1 := geoBits_lt hd n
        have h2 : 2 ^ (n * d) * 2 ≤ 2 ^ k := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hk
        omega
      rw [Nat.testBit_lt_two_pow hlt]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨hk1, hk2⟩
      obtain ⟨t, rfl⟩ : ∃ t, k = n * d + t := ⟨k - n * d, by omega⟩
      have ht : t < d := by nlinarith
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht] at hk2
      omega

/-- The `L`-bit mask of the class `r mod d`. -/
def maskOf (L r d : ℕ) : ℕ := ((2 ^ L - 1) / (2 ^ d - 1)) <<< r

theorem testBit_maskOf {L r d k : ℕ} (hd : 1 ≤ d) (hdL : d ∣ L) (hr : r < d) (hk : k < L) :
    (maskOf L r d).testBit k = true ↔ k % d = r := by
  obtain ⟨n, rfl⟩ := hdL
  rw [maskOf, mul_comm d n, div_eq_geoBits hd, Nat.testBit_shiftLeft, testBit_geoBits hd]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hrk, -, hm⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = r + t := ⟨k - r, by omega⟩
    rw [Nat.add_sub_cancel_left] at hm
    rw [Nat.add_mod, hm, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  · intro hm
    have hrk : r ≤ k := hm ▸ Nat.mod_le k d
    refine ⟨hrk, lt_of_le_of_lt (Nat.sub_le k r) (by rwa [Nat.mul_comm] at hk), ?_⟩
    have := Nat.div_add_mod k d
    rw [hm] at this
    have : k - r = d * (k / d) := by omega
    rw [this, Nat.mul_mod_right]

/-- OR of the masks of a list of classes `(r, d)`. -/
def covMask (L : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | q :: l => maskOf L q.1 q.2 ||| covMask L l

theorem exists_of_testBit_covMask {L k : ℕ} :
    ∀ l : List (ℕ × ℕ), (covMask L l).testBit k = true → ∃ q ∈ l, (maskOf L q.1 q.2).testBit k = true
  | [], h => by simp [covMask] at h
  | q :: l, h => by
    rw [covMask, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨q, List.mem_cons_self .., h⟩
    · obtain ⟨q', hq', h'⟩ := exists_of_testBit_covMask l h
      exact ⟨q', List.mem_cons_of_mem _ hq', h'⟩

/-- **Soundness of the mask check.**  If the masks OR to `2^L − 1`, every `k < L` lies in a class. -/
theorem covers_of_covMask {L : ℕ} (l : List (ℕ × ℕ))
    (hl : ∀ q ∈ l, 1 ≤ q.2 ∧ q.2 ∣ L ∧ q.1 < q.2) (h : covMask L l = 2 ^ L - 1) (k : ℕ)
    (hk : k < L) : ∃ q ∈ l, k % q.2 = q.1 := by
  have hb : (covMask L l).testBit k = true := by
    rw [h, Nat.testBit_two_pow_sub_one]; simpa using hk
  obtain ⟨q, hq, hbit⟩ := exists_of_testBit_covMask l hb
  obtain ⟨h1, h2, h3⟩ := hl q hq
  exact ⟨q, hq, (testBit_maskOf h1 h2 h3 hk).1 hbit⟩

/-! ## The witness -/

/-- The 102 congruences `x ≡ r (mod 2^a 3^b 5^c)` as `(r, a, b, c)`. -/
def w111 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (3, 3, 0, 0), (5, 0, 2, 0), (4, 1, 0, 1), (9, 2, 1, 0), (7, 0, 1, 1), (7, 4, 0, 0),
  (2, 1, 2, 0), (0, 2, 0, 1), (13, 3, 1, 0), (18, 0, 0, 2), (17, 0, 3, 0), (16, 1, 1, 1),
  (15, 5, 0, 0), (29, 2, 2, 0), (10, 3, 0, 1), (27, 0, 2, 1), (1, 4, 1, 0), (38, 1, 0, 2),
  (8, 1, 3, 0), (36, 2, 1, 1), (63, 6, 0, 0), (30, 3, 2, 0), (58, 0, 1, 2), (70, 4, 0, 1),
  (42, 1, 2, 1), (73, 5, 1, 0), (48, 2, 0, 2), (53, 2, 3, 0), (66, 3, 1, 1), (31, 7, 0, 0),
  (26, 0, 3, 1), (78, 4, 2, 0), (28, 1, 1, 2), (110, 5, 0, 1), (12, 2, 2, 1), (121, 6, 1, 0),
  (98, 3, 0, 2), (89, 3, 3, 0), (153, 0, 2, 2), (6, 4, 1, 1), (223, 8, 0, 0), (242, 1, 3, 1),
  (126, 5, 2, 0), (108, 2, 1, 2), (30, 6, 0, 1), (282, 3, 2, 1), (217, 7, 1, 0), (198, 4, 0, 2),
  (413, 4, 3, 0), (78, 1, 2, 2), (190, 5, 1, 1), (458, 2, 3, 1), (217, 6, 2, 0), (258, 3, 1, 2),
  (95, 7, 0, 1), (3, 0, 3, 2), (126, 4, 2, 1), (351, 8, 1, 0), (398, 5, 0, 2), (629, 5, 3, 0),
  (228, 2, 2, 2), (601, 6, 1, 1), (728, 3, 3, 1), (25, 7, 2, 0), (1158, 4, 1, 2), (1119, 8, 0, 1),
  (1128, 1, 3, 2), (197, 5, 2, 1), (1598, 6, 0, 2), (197, 6, 3, 0), (908, 3, 2, 2), (991, 7, 1, 1),
  (1925, 4, 3, 1), (1631, 8, 2, 0), (2398, 5, 1, 2), (1578, 2, 3, 2), (409, 6, 2, 1), (863, 7, 0, 2),
  (1061, 7, 3, 0), (558, 4, 2, 2), (2143, 8, 1, 1), (350, 5, 3, 1), (1753, 6, 1, 2), (3428, 3, 3, 2),
  (3865, 7, 2, 1), (2073, 8, 0, 2), (2789, 8, 3, 0), (2713, 5, 2, 2), (1061, 6, 3, 1), (8473, 7, 1, 2),
  (2303, 4, 3, 2), (3167, 8, 2, 1), (12383, 6, 2, 2), (2789, 7, 3, 1), (16223, 8, 1, 2), (21311, 5, 3, 2),
  (28133, 7, 2, 2), (16991, 8, 3, 1), (9503, 6, 3, 2), (22373, 8, 2, 2), (68453, 7, 3, 2), (103013, 8, 3, 2)]

/-- The witness as `(residue, modulus)` pairs. -/
def l111 : List (ℕ × ℕ) := w111.map fun w => (w.1, 2 ^ w.2.1 * 3 ^ w.2.2.1 * 5 ^ w.2.2.2)

/-- The witness as a congruence system. -/
def S111 : CongruenceSystem := (l111.map fun q => ((q.1 : ℤ), q.2)).toFinset

theorem l111_ok : ∀ q ∈ l111, 1 ≤ q.2 ∧ q.2 ∣ 172800 ∧ q.1 < q.2 ∧ 8 ≤ q.2 := by
  have : l111.all (fun q => decide (1 ≤ q.2 ∧ q.2 ∣ 172800 ∧ q.1 < q.2 ∧ 8 ≤ q.2)) = true := by
    decide +kernel
  intro q hq
  simpa using List.all_eq_true.1 this q hq

theorem l111_nodup : (l111.map Prod.snd).Nodup := by decide +kernel

theorem covMask_l111 : covMask 172800 l111 = 2 ^ 172800 - 1 := by decide +kernel

theorem mem_S111 {p : ℤ × ℕ} : p ∈ S111 ↔ ∃ q ∈ l111, ((q.1 : ℤ), q.2) = p := by
  simp [S111]

theorem S111_isCovering : IsCovering S111 := by
  intro n
  have hL : (0 : ℤ) < 172800 := by norm_num
  set k := (n % 172800).toNat with hk
  have hk' : (k : ℤ) = n % 172800 := Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne')
  have hkL : k < 172800 := by
    have := Int.emod_lt_of_pos n hL; omega
  obtain ⟨q, hq, hmod⟩ := covers_of_covMask l111
    (fun q hq => ⟨(l111_ok q hq).1, (l111_ok q hq).2.1, (l111_ok q hq).2.2.1⟩) covMask_l111 k hkL
  refine ⟨((q.1 : ℤ), q.2), mem_S111.2 ⟨q, hq, rfl⟩, ?_⟩
  have hdL : (q.2 : ℤ) ∣ 172800 := by exact_mod_cast (l111_ok q hq).2.1
  have h1 : n ≡ k [ZMOD 172800] := by rw [hk']; exact (Int.mod_modEq n 172800).symm
  have h2 : (k : ℤ) ≡ q.1 [ZMOD q.2] := by
    rw [← hmod]; exact_mod_cast (Int.natCast_mod k q.2 ▸ (Int.mod_modEq (k : ℤ) q.2).symm)
  exact (Int.ModEq.of_dvd hdL h1).trans h2

theorem S111_smoothCovering : IsSmoothCovering 8 S111 := by
  refine ⟨⟨S111_isCovering, ?_, ?_⟩, ?_⟩
  · intro p hp p' hp' h
    obtain ⟨q, hq, rfl⟩ := mem_S111.1 hp
    obtain ⟨q', hq', rfl⟩ := mem_S111.1 hp'
    simp only at h
    have := List.inj_on_of_nodup_map l111_nodup hq hq' h
    rw [this]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_S111.1 hp
    have := (l111_ok q hq).2.2.2; simp only; omega
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_S111.1 hp
    refine ⟨(l111_ok q hq).2.2.2, ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨w.2.1, w.2.2.1, w.2.2.2, rfl⟩

theorem lcm_S111 : lcmModuli S111 = 2 ^ 8 * 3 ^ 3 * 5 ^ 2 := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_S111.1 hp
    exact (l111_ok q hq).2.1
  · have h256 : (256 : ℕ) ∣ lcmModuli S111 :=
      Finset.dvd_lcm (s := S111) (f := Prod.snd) (b := ((223 : ℤ), 256)) (by
        rw [mem_S111]; exact ⟨(223, 256), by decide +kernel, rfl⟩)
    have h27 : (27 : ℕ) ∣ lcmModuli S111 :=
      Finset.dvd_lcm (s := S111) (f := Prod.snd) (b := ((17 : ℤ), 27)) (by
        rw [mem_S111]; exact ⟨(17, 27), by decide +kernel, rfl⟩)
    have h25 : (25 : ℕ) ∣ lcmModuli S111 :=
      Finset.dvd_lcm (s := S111) (f := Prod.snd) (b := ((18 : ℤ), 25)) (by
        rw [mem_S111]; exact ⟨(18, 25), by decide +kernel, rfl⟩)
    have h1 : 256 * 27 ∣ lcmModuli S111 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h256 h27
    have h2 : 256 * 27 * 25 ∣ lcmModuli S111 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h25
    norm_num at h2 ⊢; exact h2

theorem hklt_thm_1_11_proof :
    ∃ S : CongruenceSystem, IsSmoothCovering 8 S ∧ lcmModuli S = 2 ^ 8 * 3 ^ 3 * 5 ^ 2 :=
  ⟨S111, S111_smoothCovering, lcm_S111⟩

end LeanFormalizations.CoveringSmooth235
