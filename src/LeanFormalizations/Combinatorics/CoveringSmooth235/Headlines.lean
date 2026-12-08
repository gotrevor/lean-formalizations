/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Specs

/-!
# The headlines from the criterion

Each headline is `criterion` applied to one `Spec`, whose certificate `Spec.ok` is decided by the
kernel (`decide +kernel`, no `native_decide`).  The exact bounds are mirrored in
`scripts/covering-smooth235/lean_mirror.py`.
-/

namespace LeanFormalizations.CoveringSmooth235

open Finset

/-! ## Glue -/

theorem shape_mod {p : ℤ × ℕ} (h : IsSmooth235 p.2) : (shape p).mod = p.2 := by
  simp only [Shape.mod, shape]; exact (smooth_eq h).symm

theorem allowed_of (σ : Spec) {p : ℤ × ℕ} (hsm : IsSmooth235 p.2) (hK : σ.K ≤ p.2)
    (hcaps : σ.inCaps (shape p) = true) (hdrop : p.2 ∉ σ.drop) : σ.allowed (shape p) = true := by
  simp only [Spec.allowed, hcaps, Bool.true_and, Bool.not_eq_true', Spec.bad, shape_mod hsm]
  have h1 : decide ((shape p).mod < σ.K) = false := by
    rw [shape_mod hsm]; exact decide_eq_false (by omega)
  have h2 : σ.drop.contains p.2 = false := by
    simpa using hdrop
  simp [Nat.not_lt.2 hK, hdrop]

theorem lcmModuli_ne_zero {S : CongruenceSystem} (h : ∀ p ∈ S, 1 < p.2) : lcmModuli S ≠ 0 := by
  rw [lcmModuli, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨p, hp, h0⟩
  have := h p hp; omega

theorem modulus_dvd_lcm {S : CongruenceSystem} {p : ℤ × ℕ} (hp : p ∈ S) : p.2 ∣ lcmModuli S :=
  dvd_lcm hp

/-- If `q^(k+1) ∤ n` then every divisor of `n` has `q`-exponent `≤ k`. -/
theorem factorization_le_of_not_dvd {m n q k : ℕ} (hq : q.Prime) (hn : n ≠ 0) (hmn : m ∣ n)
    (h : ¬ q ^ (k + 1) ∣ n) : m.factorization q ≤ k := by
  have hm : m ≠ 0 := fun h0 => hn (Nat.eq_zero_of_zero_dvd (h0 ▸ hmn))
  have h1 : m.factorization q ≤ n.factorization q := (Nat.factorization_le_iff_dvd hm hn).2 hmn q
  have h2 : ¬ k + 1 ≤ n.factorization q := fun h' => h ((hq.pow_dvd_iff_le_factorization hn).2 h')
  omega

/-- If `m ∣ n` then the `q`-exponent of `m` is at most that of `n`. -/
theorem factorization_le_of_dvd {m n q : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) :
    m.factorization q ≤ n.factorization q := by
  have hm : m ≠ 0 := fun h0 => hn (Nat.eq_zero_of_zero_dvd (h0 ▸ hmn))
  exact (Nat.factorization_le_iff_dvd hm hn).2 hmn q

/-! ## Headlines -/

theorem hklt_thm_1_12_proof : ¬ ∃ S : CongruenceSystem, IsSmoothCovering 10 S := by
  rintro ⟨S, hS, hK⟩
  refine criterion spec_1_12 spec_1_12_ok S hS (fun p hp => (hK p hp).2) fun p hp => ?_
  exact allowed_of _ (hK p hp).2 (hK p hp).1 (by simp [Spec.inCaps, capOK, spec_1_12])
    (by simp [spec_1_12])

/-- Exponent bound on a modulus from a non-divisibility of the lcm. -/
theorem exp_le_of_not_dvd {K : ℕ} {S : CongruenceSystem} (hS : IsSmoothCovering K S) {p : ℤ × ℕ}
    (hp : p ∈ S) {q k : ℕ} (hq : q.Prime) (h : ¬ q ^ (k + 1) ∣ lcmModuli S) :
    p.2.factorization q ≤ k :=
  factorization_le_of_not_dvd hq (lcmModuli_ne_zero fun p hp => hS.1.2.2 p hp)
    (modulus_dvd_lcm hp) h

/-- Exponent bound on a modulus from a divisibility of the lcm. -/
theorem exp_le_of_lcm_dvd {K : ℕ} {S : CongruenceSystem} (hS : IsSmoothCovering K S)
    {p : ℤ × ℕ} (hp : p ∈ S) {M : ℕ} (hM : M ≠ 0) (h : lcmModuli S ∣ M) (q : ℕ) :
    p.2.factorization q ≤ M.factorization q :=
  factorization_le_of_dvd hM ((modulus_dvd_lcm hp).trans h)

/-- The criterion for a `Spec` with no deleted moduli and `K ≤ K₀`, phrased for
`IsSmoothCovering K₀`. -/
theorem no_covering_of_caps (σ : Spec) (hσ : σ.ok = true) (hdrop : σ.drop = []) {K₀ : ℕ}
    (hK : σ.K ≤ K₀) (S : CongruenceSystem) (hS : IsSmoothCovering K₀ S)
    (hcaps : ∀ p ∈ S, σ.inCaps (shape p) = true) : False :=
  criterion σ hσ S hS.1 (fun p hp => (hS.2 p hp).2) fun p hp =>
    allowed_of σ (hS.2 p hp).2 (hK.trans (hS.2 p hp).1) (hcaps p hp) (by simp [hdrop])

/-! ### Least modulus 9: prime powers dividing the lcm -/

theorem K9_25 (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) : 25 ∣ lcmModuli S := by
  by_contra h
  refine no_covering_of_caps spec_25 spec_25_ok rfl (by decide) S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_25, capOK, shape, e5, Bool.true_and, decide_eq_true_eq]
  exact exp_le_of_not_dvd hS hp Nat.prime_five (k := 1) (by simpa using h)

theorem K9_27 (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) : 27 ∣ lcmModuli S := by
  by_contra h
  refine no_covering_of_caps spec_27 spec_27_ok rfl (by decide) S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_27, capOK, shape, e3, Bool.true_and, Bool.and_true,
    decide_eq_true_eq]
  exact exp_le_of_not_dvd hS hp Nat.prime_three (k := 2) (by simpa using h)

theorem K9_32 (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) : 32 ∣ lcmModuli S := by
  by_contra h
  refine no_covering_of_caps spec_32 spec_32_ok rfl (by decide) S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_32, capOK, shape, e2, Bool.and_true, decide_eq_true_eq]
  exact exp_le_of_not_dvd hS hp Nat.prime_two (k := 4) (by simpa using h)

theorem K9_64 (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) : 64 ∣ lcmModuli S := by
  by_contra h
  refine no_covering_of_caps spec_64 spec_64_ok rfl (by decide) S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_64, capOK, shape, e2, Bool.and_true, decide_eq_true_eq]
  exact exp_le_of_not_dvd hS hp Nat.prime_two (k := 5) (by simpa using h)

theorem K9_81 (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) : 81 ∣ lcmModuli S := by
  by_contra h
  refine no_covering_of_caps spec_81 spec_81_ok rfl (by decide) S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_81, capOK, shape, e3, Bool.true_and, Bool.and_true,
    decide_eq_true_eq]
  exact exp_le_of_not_dvd hS hp Nat.prime_three (k := 3) (by simpa using h)

theorem K9_129600 (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) : 129600 ∣ lcmModuli S := by
  have h1 := K9_64 S hS
  have h2 := K9_81 S hS
  have h3 := K9_25 S hS
  have h12 : 64 * 81 ∣ lcmModuli S := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h2
  have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h12 h3
  simpa using this

/-! ### Least modulus 9: `L ≥ 1296000` -/

set_option maxHeartbeats 1000000 in
theorem K9_lcm_ge_proof (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    1296000 ≤ lcmModuli S := by
  have hL := lcmModuli_ne_zero fun p hp => hS.1.2.2 p hp
  have d64 := K9_64 S hS
  have d81 := K9_81 S hS
  have d25 := K9_25 S hS
  -- the four extra exclusions, as disjunctions of divisibilities
  have E1 : 243 ∣ lcmModuli S ∨ 125 ∣ lcmModuli S := by
    by_contra h; push_neg at h
    refine no_covering_of_caps spec_b4c2 spec_b4c2_ok rfl (by decide) S hS fun p hp => ?_
    simp only [Spec.inCaps, spec_b4c2, capOK, shape, e3, e5, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨exp_le_of_not_dvd hS hp Nat.prime_three (k := 4) (by simpa using h.1),
      exp_le_of_not_dvd hS hp Nat.prime_five (k := 2) (by simpa using h.2)⟩
  have E2 : 128 ∣ lcmModuli S ∨ 125 ∣ lcmModuli S := by
    by_contra h; push_neg at h
    refine no_covering_of_caps spec_a6c2 spec_a6c2_ok rfl (by decide) S hS fun p hp => ?_
    simp only [Spec.inCaps, spec_a6c2, capOK, shape, e2, e5, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨exp_le_of_not_dvd hS hp Nat.prime_two (k := 6) (by simpa using h.1),
      exp_le_of_not_dvd hS hp Nat.prime_five (k := 2) (by simpa using h.2)⟩
  have E3 : 256 ∣ lcmModuli S ∨ 6561 ∣ lcmModuli S ∨ 125 ∣ lcmModuli S := by
    by_contra h; push_neg at h
    refine no_covering_of_caps spec_772 spec_772_ok rfl (by decide) S hS fun p hp => ?_
    simp only [Spec.inCaps, spec_772, capOK, shape, e2, e3, e5, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨exp_le_of_not_dvd hS hp Nat.prime_two (k := 7) (by simpa using h.1),
      exp_le_of_not_dvd hS hp Nat.prime_three (k := 7) (by simpa using h.2.1)⟩,
      exp_le_of_not_dvd hS hp Nat.prime_five (k := 2) (by simpa using h.2.2)⟩
  have E4 : 128 ∣ lcmModuli S ∨ 243 ∣ lcmModuli S ∨ 3125 ∣ lcmModuli S := by
    by_contra h; push_neg at h
    refine no_covering_of_caps spec_644 spec_644_ok rfl (by decide) S hS fun p hp => ?_
    simp only [Spec.inCaps, spec_644, capOK, shape, e2, e3, e5, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨exp_le_of_not_dvd hS hp Nat.prime_two (k := 6) (by simpa using h.1),
      exp_le_of_not_dvd hS hp Nat.prime_three (k := 4) (by simpa using h.2.1)⟩,
      exp_le_of_not_dvd hS hp Nat.prime_five (k := 4) (by simpa using h.2.2)⟩
  -- three coprime prime powers dividing `L` bound it below
  have key : ∀ x y z : ℕ, Nat.Coprime x y → Nat.Coprime (x * y) z → x ∣ lcmModuli S →
      y ∣ lcmModuli S → z ∣ lcmModuli S → x * y * z ≤ lcmModuli S := fun x y z hxy hxyz hx hy hz =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero hL)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hxyz (Nat.Coprime.mul_dvd_of_dvd_of_dvd hxy hx hy) hz)
  have fin : ∀ x y z : ℕ, x * y * z ≤ lcmModuli S → 1296000 ≤ x * y * z → 1296000 ≤ lcmModuli S :=
    fun _ _ _ h1 h2 => h2.trans h1
  by_cases h125 : 125 ∣ lcmModuli S
  · rcases E4 with h | h | h
    · exact fin _ _ _ (key 128 81 125 (by norm_num) (by norm_num) h d81 h125) (by norm_num)
    · exact fin _ _ _ (key 64 243 125 (by norm_num) (by norm_num) d64 h h125) (by norm_num)
    · exact fin _ _ _ (key 64 81 3125 (by norm_num) (by norm_num) d64 d81 h) (by norm_num)
  · have h243 := E1.resolve_right h125
    have h128 := E2.resolve_right h125
    rcases E3 with h | h | h
    · exact fin _ _ _ (key 256 243 25 (by norm_num) (by norm_num) h h243 d25) (by norm_num)
    · exact fin _ _ _ (key 128 6561 25 (by norm_num) (by norm_num) h128 h d25) (by norm_num)
    · exact absurd h h125

/-! ### Least modulus 9: forced moduli -/

theorem K9_forced (d : ℕ) (hσ : (spec_drop d).ok = true) (S : CongruenceSystem)
    (hS : IsSmoothCovering 9 S) : ∃ p ∈ S, p.2 = d := by
  by_contra h
  push_neg at h
  exact criterion (spec_drop d) hσ S hS.1 (fun p hp => (hS.2 p hp).2) fun p hp =>
    allowed_of _ (hS.2 p hp).2 (hS.2 p hp).1 (by simp [Spec.inCaps, capOK, spec_drop])
      (by simp [spec_drop, h p hp])

theorem K9_forced_moduli_proof (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    ∀ d ∈ ({9, 10, 12, 15, 16, 18, 20, 30} : Finset ℕ), ∃ p ∈ S, p.2 = d := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact K9_forced _ spec_drop9_ok S hS
  · exact K9_forced _ spec_drop10_ok S hS
  · exact K9_forced _ spec_drop12_ok S hS
  · exact K9_forced _ spec_drop15_ok S hS
  · exact K9_forced _ spec_drop16_ok S hS
  · exact K9_forced _ spec_drop18_ok S hS
  · exact K9_forced _ spec_drop20_ok S hS
  · exact K9_forced _ spec_drop30_ok S hS

/-! ### Least modulus 8 (HKLT Problem 3) -/

theorem K8_a (S : CongruenceSystem) (hS : IsSmoothCovering 8 S)
    (hL : lcmModuli S ∣ 2 ^ 8 * 3 ^ 2 * 5 ^ 2) : False := by
  obtain ⟨-, h3, h5⟩ := factorization_smooth 8 2 2
  refine no_covering_of_caps spec_K8a spec_K8a_ok rfl le_rfl S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_K8a, capOK, shape, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨h3 ▸ exp_le_of_lcm_dvd hS hp (by norm_num) hL 3,
    h5 ▸ exp_le_of_lcm_dvd hS hp (by norm_num) hL 5⟩

theorem K8_b (S : CongruenceSystem) (hS : IsSmoothCovering 8 S)
    (hL : lcmModuli S ∣ 2 ^ 8 * 3 ^ 3 * 5) : False := by
  obtain ⟨h2, -, h5⟩ := factorization_smooth 8 3 1
  rw [pow_one] at h2 h5
  refine no_covering_of_caps spec_K8b spec_K8b_ok rfl le_rfl S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_K8b, capOK, shape, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨h2 ▸ exp_le_of_lcm_dvd hS hp (by norm_num) hL 2,
    h5 ▸ exp_le_of_lcm_dvd hS hp (by norm_num) hL 5⟩

end LeanFormalizations.CoveringSmooth235
