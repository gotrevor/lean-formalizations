/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2Game

/-!
# HKLT Problem 2: from coverings to the level-state game

`hklt_problem2_of_root`: if the start state of the game (level `0`, one full point, the families
`9, 15, 45` still to place) admits no covering completion, then HKLT Problem 2 holds.  A covering
`S` with lcm dividing `2^a 3^2 5` gives the completion of depth `N = a`: the class of `S` with
modulus `2^j 3^b 5^c` (if any) is the class of family `(b, c)` at depth `j` (at level `0` when
`j = 0`), with residues read off mod `2^j`, `3^b`, `5^c`.  A leaf `(n, u, v)` is the integer
`x ≡ n (2^a), x ≡ u (9), x ≡ v (5)`; the class of `S` covering `x` covers the leaf.
-/

namespace LeanFormalizations.CoveringSmooth235.P2Game

open LeanFormalizations.CoveringSmooth235

theorem mod_toNat_of_modEq {y : ℕ} {r : ℤ} {q : ℕ} (h : (y : ℤ) ≡ r [ZMOD (q : ℤ)]) :
    y % q = (r % (q : ℤ)).toNat := by
  unfold Int.ModEq at h
  rw [← h, ← Int.natCast_mod, Int.toNat_natCast]

theorem i0_le_of_ge_six {b c j : ℕ} (hb : b ≤ 2) (hc : c ≤ 1) (h6 : 6 ≤ 2 ^ j * 3 ^ b * 5 ^ c) :
    i0 (b, c) ≤ j := by
  unfold i0
  rcases Nat.lt_or_ge j 3 with hj | hj
  · interval_cases j <;> interval_cases b <;> interval_cases c <;> simp_all
  · split_ifs <;> omega

/-- **The bridge.**  No covering completion of the start state ⟹ HKLT Problem 2. -/
theorem hklt_problem2_of_root (h : Sem 0 [[31, 31, 31, 31, 31, 31, 31, 31, 31]] (famsAt 0)) :
    HKLTProblem2 := by
  intro a S hS hL
  classical
  have hS' := hS
  obtain ⟨⟨hcov, hinj, _⟩, hsm⟩ := hS'
  let res : ℕ → ℤ := fun m => if hm : ∃ p ∈ S, p.2 = m then (Classical.choose hm).1 else 0
  have hres : ∀ p ∈ S, res p.2 = p.1 := by
    intro p hp
    have hm : ∃ q ∈ S, q.2 = p.2 := ⟨p, hp, rfl⟩
    simp only [res, dif_pos hm]
    obtain ⟨hq, hq2⟩ := Classical.choose_spec hm
    rw [hinj hq hp hq2]
  let md : Fam → ℕ → ℕ := fun f j => 2 ^ j * 3 ^ f.1 * 5 ^ f.2
  let tn : ℤ → ℕ → ℕ := fun r q => (r % (q : ℤ)).toNat
  apply h a (fun f => (0, tn (res (md f 0)) (3 ^ f.1), tn (res (md f 0)) (5 ^ f.2)))
    (fun f t => (0, tn (res (md f t)) (2 ^ t), tn (res (md f t)) (3 ^ f.1),
      tn (res (md f t)) (5 ^ f.2)))
  intro i u v n hu hv hm hn
  have hi : i = 0 := by have := lt_of_mem hm; simp at this; omega
  -- the integer at the leaf
  have c95 : Nat.Coprime 9 5 := by norm_num
  have c45 : Nat.Coprime (2 ^ a) 45 := Nat.Coprime.pow_left a (by norm_num)
  set w := (Nat.chineseRemainder c95 u v : ℕ) with hw
  have hw9 : w ≡ u [MOD 9] := (Nat.chineseRemainder c95 u v).2.1
  have hw5 : w ≡ v [MOD 5] := (Nat.chineseRemainder c95 u v).2.2
  set x := (Nat.chineseRemainder c45 n w : ℕ) with hx
  have hx2 : x ≡ n [MOD 2 ^ a] := (Nat.chineseRemainder c45 n w).2.1
  have hx45 : x ≡ w [MOD 45] := (Nat.chineseRemainder c45 n w).2.2
  have hx9 : x ≡ u [MOD 9] := (Nat.ModEq.of_dvd (by norm_num) hx45).trans hw9
  have hx5 : x ≡ v [MOD 5] := (Nat.ModEq.of_dvd (by norm_num) hx45).trans hw5
  obtain ⟨p, hp, hpx⟩ := hcov (x : ℤ)
  obtain ⟨h6, j, b, c, hpm⟩ := hsm p hp
  -- exponent bounds
  have hL' : lcmModuli S ∣ 2 ^ a * 3 ^ 2 * 5 ^ 1 := by simpa using hL
  obtain ⟨f2, f3, f5⟩ := factorization_smooth a 2 1
  obtain ⟨g2, g3, g5⟩ := factorization_smooth j b c
  have hj : j ≤ a := by
    have := exp_le_of_lcm_dvd hS hp (by norm_num) hL' 2
    rw [hpm] at this; unfold e2 at g2 f2; omega
  have hb : b ≤ 2 := by
    have := exp_le_of_lcm_dvd hS hp (by norm_num) hL' 3
    rw [hpm] at this; unfold e3 at g3 f3; omega
  have hc : c ≤ 1 := by
    have := exp_le_of_lcm_dvd hS hp (by norm_num) hL' 5
    rw [hpm] at this; unfold e5 at g5 f5; omega
  have hf : ((b, c) : Fam) ∈ fams := by
    simp only [fams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    omega
  have hi0 : i0 (b, c) ≤ j := i0_le_of_ge_six hb hc (hpm ▸ h6)
  have hmd : md (b, c) j = p.2 := hpm.symm
  have hrp : res (md (b, c) j) = p.1 := by rw [hmd]; exact hres p hp
  -- residues of the leaf
  have hpx' : (x : ℤ) ≡ p.1 [ZMOD ((2 ^ j * 3 ^ b * 5 ^ c : ℕ) : ℤ)] := by rw [← hpm]; exact hpx
  have hpx2 : (x : ℤ) ≡ p.1 [ZMOD ((2 ^ j : ℕ) : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 ⟨3 ^ b * 5 ^ c, by ring⟩) hpx'
  have hpx3 : (x : ℤ) ≡ p.1 [ZMOD ((3 ^ b : ℕ) : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 ⟨2 ^ j * 5 ^ c, by ring⟩) hpx'
  have hpx5 : (x : ℤ) ≡ p.1 [ZMOD ((5 ^ c : ℕ) : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 ⟨2 ^ j * 3 ^ b, by ring⟩) hpx'
  have hu3 : u % 3 ^ b = tn p.1 (3 ^ b) := by
    apply mod_toNat_of_modEq
    have h9 : (u : ℤ) ≡ x [ZMOD ((3 ^ b : ℕ) : ℤ)] := Int.natCast_modEq_iff.2
      (Nat.ModEq.of_dvd ((Nat.pow_dvd_pow 3 hb).trans (by norm_num)) hx9.symm)
    exact h9.trans hpx3
  have hv5 : v % 5 ^ c = tn p.1 (5 ^ c) := by
    apply mod_toNat_of_modEq
    have h5 : (v : ℤ) ≡ x [ZMOD ((5 ^ c : ℕ) : ℤ)] := Int.natCast_modEq_iff.2
      (Nat.ModEq.of_dvd ((Nat.pow_dvd_pow 5 hc).trans (by norm_num)) hx5.symm)
    exact h5.trans hpx5
  have hn2 : n % 2 ^ j = tn p.1 (2 ^ j) := by
    apply mod_toNat_of_modEq
    have h2 : (n : ℤ) ≡ x [ZMOD ((2 ^ j : ℕ) : ℤ)] := Int.natCast_modEq_iff.2
      (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hj) hx2.symm)
    exact h2.trans hpx2
  subst hi
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · left
    refine ⟨(b, c), ?_, rfl, ?_⟩
    · simp only [famsAt, List.mem_filter, decide_eq_true_eq]; exact ⟨hf, hi0⟩
    · simp only [inCls]; rw [hrp]; exact ⟨hu3, hv5⟩
  · right
    refine ⟨(b, c), hf, j, hjpos, hj, by omega, rfl, ?_, ?_⟩
    · simp only; rw [hrp]; exact hn2
    · simp only [inCls]; rw [hrp]; exact ⟨hu3, hv5⟩

end LeanFormalizations.CoveringSmooth235.P2Game
