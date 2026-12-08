/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import LeanFormalizations.Combinatorics.CoveringSmooth235.Headlines

/-!
# HKLT Problem 2: least modulus 6, lcm `2^a 3^2 5` (statement + the cases `a ≤ 5`)

Source: Harrington–Klein–Lowrance–Trifonov, arXiv 2605.18644v1, §2 Problem 2, verbatim:
"Establish whether or not there exists a positive integer `a` such that there exists a distinct
covering system with minimum modulus 6 and an LCM of its moduli `2^a 3^2 5`.  We conjecture that
such a covering does not exist."  Context (their Theorem 1.10): there IS a strong distinct infinite
covering with least modulus 6 and all moduli `2^a 3^b 5^c`, `b ≤ 2`, `c ≤ 1`; it uses every
available modulus, through six infinite chains `2^a ↑ d` (`d ∣ 45`), each covering a residue class
only in the limit.  So the problem is the finite-versus-infinite gap, the same phenomenon as Lemma C
(`K9_no_one_parity_design`: strictness from finiteness alone).

Status of the cases.  Every `a`: proved as `hklt_problem2` (`Problem2Potential.lean`), by the
level-state game.  `a ≤ 5`: also proved in this file by the uniform criterion (`spec_K6`, `74/75`).
`a = 6`: HKLT get it from Klein's `L ≥ 5040` for least modulus 6 (integer programming); the criterion
gives `151/147 > 1` there and does not reach it.  Controls: the criterion does not exclude
the known least-modulus-6 coverings at caps `(5,2,2)` (Krukenberg, `L = 7200`; bound `689/600`) and
`(6,3,1)` (HKLT Thm 1.8(viii), `L = 8640`; `170/147`), nor caps `(∞,2,1)` (`77/72`), where Theorem 1.10's
infinite covering lives.  Any proof for all `a` must read zero slack on that infinite covering.
-/

namespace LeanFormalizations.CoveringSmooth235

/-- **HKLT Problem 2 at a fixed `a`.**  No distinct covering system with all moduli
`2^i 3^j 5^k ≥ 6` has its lcm dividing `2^a 3^2 5`. -/
def HKLTProblem2At (a : ℕ) : Prop :=
  ∀ S : CongruenceSystem, IsSmoothCovering 6 S → ¬ lcmModuli S ∣ 2 ^ a * 3 ^ 2 * 5

/-- **HKLT Problem 2 (HKLT conjecture it true; proved here as `hklt_problem2`).**  For no `a` is there a distinct covering
system with all moduli `2^i 3^j 5^k ≥ 6` and lcm dividing `2^a 3^2 5`.

Faithfulness.  HKLT ask for least modulus exactly `6` and lcm exactly `2^a 3^2 5`.  This form allows
least modulus `≥ 6` and any divisor of `2^a 3^2 5`; it is equivalent for `a ≥ 1`, because adding
classes keeps a covering: a counterexample here becomes one of HKLT's by adding classes mod `6`,
`9`, `5 · 2^a` (distinct moduli stay distinct after dropping duplicates).

Status: proved for every `a` (`hklt_problem2`, `Problem2Potential.lean`).  The cases `a ≤ 5` also
follow from the uniform criterion (`hklt_problem2_le_five`).  The uniform criterion cannot prove it
for all `a`: a uniform uncovered-density bound would contradict HKLT Thm 1.10's strong infinite
covering.  The proof instead conditions on the shallow classes and uses the strictly shorter
`2`-adic tail of the six chains (zero slack on Theorem 1.10's covering, positive for every finite
`a`).  Non-vacuity control: `problem2_three_cap_sharp` (`Problem2Control.lean`). -/
def HKLTProblem2 : Prop := ∀ a : ℕ, HKLTProblem2At a

/-- `K = 6`, caps `(5, 2, 1)`, `δ = 2/5`: `74/75` (`certify.py 6 5 2 1`; mirror `lean_mirror.cert`). -/
def spec_K6 : Spec := ⟨6, some 5, some 2, some 1, [], 2 / 5⟩

theorem spec_K6_ok : spec_K6.ok = true := by decide +kernel

/-- **HKLT Problem 2 for `a ≤ 5`.**  No distinct covering with all moduli `2^i 3^j 5^k ≥ 6` has lcm
dividing `2^5 3^2 5 = 1440`.  By the lane's criterion (Kraft prime `5`, `74/75 < 1`); HKLT cover
`a ≤ 6` by citing Klein's computation (`L ≥ 5040`). -/
@[blueprint (title := "HKLT Problem 2 for a ≤ 5: no least-modulus-6 covering with lcm | 2^5 3^2 5")]
theorem hklt_problem2_le_five (a : ℕ) (ha : a ≤ 5) : HKLTProblem2At a := by
  intro S hS hL
  have hL' : lcmModuli S ∣ 2 ^ 5 * 3 ^ 2 * 5 :=
    hL.trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 ha) _) _)
  obtain ⟨h2, h3, h5⟩ := factorization_smooth 5 2 1
  rw [pow_one] at h2 h3 h5
  refine no_covering_of_caps spec_K6 spec_K6_ok rfl le_rfl S hS fun p hp => ?_
  simp only [Spec.inCaps, spec_K6, capOK, shape, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h2 ▸ exp_le_of_lcm_dvd hS hp (by norm_num) hL' 2,
    h3 ▸ exp_le_of_lcm_dvd hS hp (by norm_num) hL' 3⟩,
    h5 ▸ exp_le_of_lcm_dvd hS hp (by norm_num) hL' 5⟩

end LeanFormalizations.CoveringSmooth235
