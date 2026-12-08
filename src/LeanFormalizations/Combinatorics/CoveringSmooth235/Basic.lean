/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Distinct covering systems with `5`-smooth moduli: definitions (FROZEN)

Harrington–Klein–Lowrance–Trifonov (HKLT), *Covering systems where the prime divisors of all
moduli are only 2, 3, or 5*, arXiv 2605.18644v1 (18 May 2026), §1: "A covering system `C` is a set of congruences
`x ≡ r_i (mod n_i)`, `i = 1, …, k`, such that every integer satisfies at least one of the
congruences. … A distinct covering (system) is a covering where all moduli are distinct integers
greater than 1."

Neither Mathlib (v4.36.0) nor this repo defines covering systems.  The `CoveringSystem` /
`StrictCoveringSystem` structures in `lean-proofs-latest` (`ErdosProblems/Erdos277.lean`: over a
commutative semiring, with ideal moduli) are not a dependency of this repo; the
definitions below are their `ℤ` specialisation with `Ideal.span {m}` read as the modulus `m : ℕ`,
written over a `Finset` so that the lcm of the moduli is a plain `Finset.lcm`.

These definitions are frozen together with `Statement.lean`: a lap never edits them.
-/

namespace LeanFormalizations.CoveringSmooth235

/-- A finite system of congruences `x ≡ r (mod m)`, each congruence written as the pair `(r, m)`. -/
abbrev CongruenceSystem := Finset (ℤ × ℕ)

/-- `S` is a covering system: every integer satisfies at least one congruence of `S`. -/
def IsCovering (S : CongruenceSystem) : Prop :=
  ∀ n : ℤ, ∃ p ∈ S, n ≡ p.1 [ZMOD (p.2 : ℤ)]

/-- HKLT's *distinct covering system*: a covering whose moduli are pairwise distinct and all
greater than `1`.  (Two congruences with the same modulus are forbidden outright, so a family never
uses the same residue class twice.) -/
def IsDistinctCovering (S : CongruenceSystem) : Prop :=
  IsCovering S ∧ Set.InjOn Prod.snd (S : Set (ℤ × ℕ)) ∧ ∀ p ∈ S, 1 < p.2

/-- `m` is of the form `2^a 3^b 5^c` with `a b c : ℕ` (equivalently, `m` is `5`-smooth and
nonzero). -/
def IsSmooth235 (m : ℕ) : Prop :=
  ∃ a b c : ℕ, m = 2 ^ a * 3 ^ b * 5 ^ c

/-- The least common multiple of the moduli of `S` (HKLT's `L(C)`). -/
def lcmModuli (S : CongruenceSystem) : ℕ :=
  S.lcm Prod.snd

/-- The standing hypothesis of the lane: `S` is a distinct covering system all of whose moduli are
of the form `2^a 3^b 5^c` and at least `K`.  "All moduli `≥ K`" is the least-modulus condition
`m ≥ K`; HKLT's "minimum modulus `K`" is the case where some modulus equals `K`, so a theorem
proved under `IsSmoothCovering K S` is at least as strong as HKLT's least-modulus-`K` form. -/
def IsSmoothCovering (K : ℕ) (S : CongruenceSystem) : Prop :=
  IsDistinctCovering S ∧ ∀ p ∈ S, K ≤ p.2 ∧ IsSmooth235 p.2

/-- Davenport's 1952 distinct covering (HKLT display (1)):
`x ≡ 1 (mod 2), x ≡ 2 (mod 4), x ≡ 0 (mod 3), x ≡ 4 (mod 6), x ≡ 8 (mod 12)`.
Used only as a non-vacuity control for the definitions. -/
def davenport : CongruenceSystem :=
  {(1, 2), (2, 4), (0, 3), (4, 6), (8, 12)}

end LeanFormalizations.CoveringSmooth235
