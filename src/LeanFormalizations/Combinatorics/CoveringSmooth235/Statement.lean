/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import LeanFormalizations.Combinatorics.CoveringSmooth235.Basic
import LeanFormalizations.Combinatorics.CoveringSmooth235.Headlines
import LeanFormalizations.Combinatorics.CoveringSmooth235.Davenport
import LeanFormalizations.Combinatorics.CoveringSmooth235.LemmaC
import LeanFormalizations.Combinatorics.CoveringSmooth235.Witness111

/-!
# HKLT Problem 1: least modulus 9, moduli `2^a 3^b 5^c` - headline statements (FROZEN)

Source: Harrington–Klein–Lowrance–Trifonov, arXiv 2605.18644v1, §2 Problem 1: "Establish whether
or not there exists a distinct covering system with minimum modulus 9 and an LCM of its moduli of
the form `2^a 3^b 5^c`, either finite or infinite.  We expect that such a covering does not exist."
The open question itself is the node `HKLTProblem1` below.

References to `NOTE.md` and `ROUND2.md` in this directory's docstrings are to the research
worker notes, which are not part of this repository.  Every result cited from them as proved is
proved here in Lean; what they offer as evidence for an open statement is evidence only.

Frozen statements:

Controls (known answers, to test the definitions and the method)
* `davenport_isSmoothCovering` - the definitions are satisfiable (Davenport 1952).
* `hklt_thm_1_11` - HKLT Thm 1.11: a least-modulus-8 covering with `L = 2^8 3^3 5^2` exists.
* `hklt_thm_1_12` - HKLT Thm 1.12: no such covering with all moduli `≥ 10` (the method's control).

Headlines for least modulus 9 (new, certified in exact arithmetic + paper proof, `NOTE.md` Thm A, B)
* `K9_twentyfive_dvd_lcm`, `K9_twentyseven_dvd_lcm`, `K9_thirtytwo_dvd_lcm`,
  `K9_sixtyfour_dvd_lcm`, `K9_eightyone_dvd_lcm` - each prime-power divides the lcm.
* `K9_129600_dvd_lcm` - `2^6 3^4 5^2 = 129600` divides the lcm (corollary of the three above).
* `K9_lcm_ge` - the lcm is at least `2^7 3^4 5^3 = 1296000`.
* `K9_forced_moduli` - the moduli `9, 10, 12, 15, 16, 18, 20, 30` all occur.
* `K9_no_one_parity_design` - the `2^a 3^b` (`a ≥ 1`) classes do not all share a parity (Lemma C).

Bonus, HKLT Problem 3 (least modulus 8)
* `K8_not_dvd_2e8_3e2_5e2`, `K8_not_dvd_2e8_3e3_5e1` - two of the three maximal proper divisors
  of HKLT's `2^8 3^3 5^2` cannot be the lcm (nor any divisor of them).

Scope: every statement is about FINITE systems.  HKLT's Problem 1 also asks about strong infinite
coverings; `NOTE.md` Prop 3 gives a uniform uncovered-density bound that covers them too, but that
extension is not stated here.
-/

namespace LeanFormalizations.CoveringSmooth235

/-! ## The open question -/

/-- **HKLT Problem 1, finite case (OPEN).**  No distinct covering system has all moduli of the form
`2^a 3^b 5^c` and at least `9`.  HKLT "expect that such a covering does not exist".

Evidence (`NOTE.md` §4): no covering found by greedy search or annealing (best uncovered fraction
`0.2%` in a restricted composite model; the same searches find `K = 8` coverings, the control); the
exact composite-model IP is infeasible at its two smallest resolutions.  The scalar distortion
bound gives `519/490 > 1` here, so the method behind the headlines below cannot close it alone;
`NOTE.md` §4.4 argues the best architecture has zero fluid slack and fails by integrality only.
Confidence that the statement is true: ~92%.  Mechanism for a proof: none known (a structure
theorem reducing to `K9_no_one_parity_design` is the candidate). -/
def HKLTProblem1 : Prop :=
  ∀ S : CongruenceSystem, ¬ IsSmoothCovering 9 S

/-! ## Controls -/

/-- **Control: the definitions are satisfiable.**  Davenport's covering is a distinct covering
with `3`-smooth moduli `≥ 2`.  A finite check (residues mod `12`).  Confidence ~99%. -/
@[blueprint (title := "Davenport's covering satisfies the definitions")]
theorem davenport_isSmoothCovering : IsSmoothCovering 2 davenport :=
  davenport_isSmoothCovering_proof

/-- **Control: HKLT Theorem 1.11** (literature, with an explicit witness).  There is a distinct
covering system with all moduli `2^a 3^b 5^c ≥ 8` and lcm `2^8 3^3 5^2 = 172800`.

So the least-modulus threshold `9` in the headlines is sharp, and the nonexistence statements are
not vacuous consequences of the definitions.  Witness: `scripts/covering-smooth235/cover_K8_8_3_2.json`
(102 congruences, modulus ↦ residue, a second covering found by `NOTE.md`'s greedy search and
verified exhaustively over `ℤ/172800` in Python).  A kernel check must not use `native_decide`;
a CRT-structured `decide` over the 2-, 3- and 5-parts is the suggested route.  Confidence ~97%. -/
@[blueprint (title := "HKLT Thm 1.11: a least-modulus-8 covering with lcm 2^8 3^3 5^2")]
theorem hklt_thm_1_11 :
    ∃ S : CongruenceSystem, IsSmoothCovering 8 S ∧ lcmModuli S = 2 ^ 8 * 3 ^ 3 * 5 ^ 2 :=
  hklt_thm_1_11_proof

/-- **Control: HKLT Theorem 1.12.**  No distinct covering system has all moduli of the form
`2^a 3^b 5^c` and at least `10` (HKLT: "then `m ≤ 9`").

HKLT prove it by a different method.  The lane's criterion (`NOTE.md` Prop 3, Kraft prime `5`,
no exponent caps) reproves it with `Bound(3/10) = 1597/1666 < 1`; it is the known-answer test of the
method, so prove it through the same criterion the headlines use.  Confidence ~97%. -/
@[blueprint (title := "HKLT Thm 1.12: no 5-smooth distinct covering with least modulus ≥ 10")]
theorem hklt_thm_1_12 : ¬ ∃ S : CongruenceSystem, IsSmoothCovering 10 S :=
  hklt_thm_1_12_proof

/-! ## Least modulus 9: the lcm (`NOTE.md` Theorem A) -/

/-- **`25 ∣ L`.**  A covering with every modulus of the form `2^a 3^b 5^c ≥ 9` has some modulus
divisible by `25`.  Criterion with caps `c ≤ 1`: `Bound(2/5) = 13/15 < 1` (worked by hand in
`NOTE.md` §1).  Confidence ~95%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: 25 divides the lcm")]
theorem K9_twentyfive_dvd_lcm (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    25 ∣ lcmModuli S :=
  K9_25 S hS

/-- **`27 ∣ L`.**  Criterion with caps `b ≤ 2`: `Bound(3/10) = 695/784 < 1`.  Confidence ~95%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: 27 divides the lcm")]
theorem K9_twentyseven_dvd_lcm (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    27 ∣ lcmModuli S :=
  K9_27 S hS

/-- **`32 ∣ L`.**  Criterion with caps `a ≤ 4`: `Bound(3/10) = 961/1050 < 1`.  Implied by
`K9_sixtyfour_dvd_lcm`; kept as the comfortable-margin stepping stone.  Confidence ~95%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: 32 divides the lcm")]
theorem K9_thirtytwo_dvd_lcm (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    32 ∣ lcmModuli S :=
  K9_32 S hS

/-- **`64 ∣ L`.**  Criterion with caps `a ≤ 5`: `Bound(3/10) = 1999/2030 < 1`.  Confidence ~95%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: 64 divides the lcm")]
theorem K9_sixtyfour_dvd_lcm (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    64 ∣ lcmModuli S :=
  K9_64 S hS

/-- **`81 ∣ L`.**  Criterion with caps `b ≤ 3`: `Bound(3/10) = 1126/1127 < 1` (thin but exact).
Confidence ~93%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: 81 divides the lcm")]
theorem K9_eightyone_dvd_lcm (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    81 ∣ lcmModuli S :=
  K9_81 S hS

/-- **`129600 = 2^6 3^4 5^2` divides `L`.**  Pure corollary of `K9_twentyfive_dvd_lcm`,
`K9_sixtyfour_dvd_lcm` and `K9_eightyone_dvd_lcm` (pairwise coprime).  Confidence ~93%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: 129600 divides the lcm")]
theorem K9_129600_dvd_lcm (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    129600 ∣ lcmModuli S :=
  K9_129600 S hS

/-- **`L ≥ 1296000 = 2^7 3^4 5^3`.**  With `L = 2^A 3^B 5^C`, the criterion also excludes the
caps `(b ≤ 4, c ≤ 2)` [`1427/1428`], `(a ≤ 6, c ≤ 2)` [`56/57`], `(7, 7, 2)` [`205971/205999`] and
`(6, 4, 4)` [`141473/141474`]; with `A ≥ 6, B ≥ 4, C ≥ 2` this forces `(A, B, C)` to dominate one
of `(7,4,3), (6,5,3), (8,5,2), (7,8,2), (6,4,5)`, the least of which is `2^7 3^4 5^3`.
Confidence ~93% (the thinnest margins of the lane). -/
@[blueprint (title := "Least modulus 9, 5-smooth: the lcm is at least 1296000")]
theorem K9_lcm_ge (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    1296000 ≤ lcmModuli S :=
  K9_lcm_ge_proof S hS

/-! ## Least modulus 9: forced moduli (`NOTE.md` Theorem B) -/

/-- **Forced moduli.**  Every covering with all moduli `2^a 3^b 5^c ≥ 9` uses each of the moduli
`9, 10, 12, 15, 16, 18, 20, 30`.  Criterion with the one modulus `d` deleted from the allowed set
(Kraft prime `5`, no caps): bounds `1597/1666, 463/490, 463/490, 479/490, 149/150, 289/294,
479/490, 487/490` respectively.  Control: deleting nothing gives `519/490 > 1`; the next candidates
`24, 27, 25` give `491/490, 673/658, 2659/2590`, so the list is exactly what the method yields.
Confidence ~93%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: moduli 9, 10, 12, 15, 16, 18, 20, 30 are forced")]
theorem K9_forced_moduli (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    ∀ d ∈ ({9, 10, 12, 15, 16, 18, 20, 30} : Finset ℕ), ∃ p ∈ S, p.2 = d :=
  K9_forced_moduli_proof S hS

/-- **Lemma C (no one-parity design).**  In a covering with all moduli `2^a 3^b 5^c ≥ 9`, the
congruences whose modulus is `2^a 3^b` with `a ≥ 1` (`12, 16, 18, 24, 32, 36, …`) do not all lie in
a single residue class mod `2`.

English proof (`NOTE.md` §4.4): if they all lie in the odd numbers, let `T` be the union of the
classes mod `9, 27, …` (density `t < 1/6`).  Every point `(x₂ even, x₃ ∉ T)` is in no `3`-smooth
class, so the Kraft sum `Σ 5^(−c)` over the `c ≥ 1` classes through it is `≥ 1` on a set of measure
`(1 − t)/2`; integrating class type by class type gives `(1 − t)/2 < (11/40)(1 − t) + 3/16`, i.e.
`t > 1/6`, a contradiction.  Hand count only, exactly tight in the limit (`lemmaC_check.py`).
Confidence ~88%. -/
@[blueprint (title := "Least modulus 9, 5-smooth: the even 3-smooth classes meet both parities")]
theorem K9_no_one_parity_design (S : CongruenceSystem) (hS : IsSmoothCovering 9 S) :
    ¬ ∃ e : ℤ, ∀ p ∈ S, (∃ a b : ℕ, 1 ≤ a ∧ p.2 = 2 ^ a * 3 ^ b) → p.1 ≡ e [ZMOD 2] :=
  fun ⟨e, he⟩ => lemmaC S hS e he

/-! ## Bonus: HKLT Problem 3 (least modulus 8) -/

/-- **Least modulus 8, lcm dividing `2^8 3^2 5^2`: impossible.**  `NOTE.md` §2 bonus,
`frontier8.py` (best of the three Kraft primes): caps `(∞, 2, 2)` give `71/72 < 1`, which covers
`(8, 2, 2)`.  HKLT expect no `m = 8` covering whose lcm is a proper divisor of their
`2^8 3^3 5^2`; of the three maximal proper divisors this and the next theorem exclude two and leave
`2^7 3^3 5^2` open.  Confidence ~90%. -/
@[blueprint (title := "Least modulus 8: no covering with lcm dividing 2^8 3^2 5^2")]
theorem K8_not_dvd_2e8_3e2_5e2 :
    ¬ ∃ S : CongruenceSystem, IsSmoothCovering 8 S ∧ lcmModuli S ∣ 2 ^ 8 * 3 ^ 2 * 5 ^ 2 :=
  fun ⟨S, hS, hL⟩ => K8_a S hS hL

/-- **Least modulus 8, lcm dividing `2^8 3^3 5`: impossible.**  `frontier8.py`: caps `(8, ∞, 1)`
are excluded with bound `8654/8685 < 1` (best of the three Kraft primes), which covers `(8, 3, 1)`.
Confidence ~90%. -/
@[blueprint (title := "Least modulus 8: no covering with lcm dividing 2^8 3^3 5")]
theorem K8_not_dvd_2e8_3e3_5e1 :
    ¬ ∃ S : CongruenceSystem, IsSmoothCovering 8 S ∧ lcmModuli S ∣ 2 ^ 8 * 3 ^ 3 * 5 :=
  fun ⟨S, hS, hL⟩ => K8_b S hS hL

end LeanFormalizations.CoveringSmooth235
