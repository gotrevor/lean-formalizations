/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The Hilbert–Waring theorem (existence form)

**Waring's problem** (Waring, 1770): for each exponent `k`, is there a *fixed* number of
`k`-th powers that suffices to represent every natural number as a sum?

**Hilbert–Waring theorem** (Hilbert, 1909): yes. For every `k ≥ 1` there is a finite `s`
such that every `n : ℕ` is a sum of at most `s` `k`-th powers.  Equivalently, the `k`-th
powers form an additive basis of finite order.  This file is the **designated audit
surface** (see `docs/notes/hilbert-waring.md`): the entire load-bearing statement is `hilbert_waring`, written
so that checking its faithfulness against the classical theorem is a 30-second human read.

## The faithfulness surface

* The `k`-th-power constraint is baked into the term `f i ^ k` — there is *no* separate
  predicate that could be subtly mis-stated (contrast a distinctness or block-sum condition).
* "a sum of *at most* `s` powers" is modelled as "a sum of *exactly* `s` summands"
  (`f : Fin s → ℕ`).  The two agree because `0 = 0 ^ k` is an allowed summand, so unused
  slots are padded with zero, and mathlib's `ℕ` starts at `0`.
* ⚠️ The one way to state this *wrong* is an inversion of the usual failure: **adding** a
  positivity hypothesis `∀ i, 0 < f i` would make the theorem **false** (e.g. `n = 1` cannot
  be a sum of exactly four *positive* squares).  Audit note: *confirm there is no positivity
  hypothesis on `f`.*
-/

open Finset

namespace LeanFormalizations.HilbertWaring

/-- **Hilbert–Waring theorem (existence of `g(k)`).**
For every exponent `k ≥ 1` there is a finite bound `s` such that every natural number `n`
is a sum of `s` `k`-th powers (unused slots padded with `0 = 0 ^ k`).  Equivalently, the
`k`-th powers form an additive basis of finite order.

Only the *existence* of `s` is claimed here — not the least value `g(k) = 2ᵏ + ⌊(3/2)ᵏ⌋ − 2`,
nor the sufficiently-large refinement `G(k)`; both are strictly harder and out of scope. -/
theorem hilbert_waring (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : ℕ, ∀ n : ℕ, ∃ f : Fin s → ℕ, n = ∑ i, f i ^ k := by
  sorry

/-! ## Machine-checked anchors

Executable evidence that the statement *computes as intended* — concrete representations of
the classic "stubborn" numbers that force `g(k)` up.  These are standalone `example`s; they
do not enter `hilbert_waring`'s axiom footprint. -/

/-- `7 = 2² + 1² + 1² + 1²` needs all four squares (witnesses `k = 2`, `s = 4`;
`g(2) = 4`, Lagrange — `7` is the smallest number requiring four). -/
example : ∃ f : Fin 4 → ℕ, (7 : ℕ) = ∑ i, f i ^ 2 :=
  ⟨![2, 1, 1, 1], by decide⟩

/-- `23 = 2³ + 2³ + 1³ + ⋯ + 1³` needs all nine cubes (witnesses `k = 3`, `s = 9`;
`g(3) = 9`, and `23` is one of only two naturals that require all nine). -/
example : ∃ f : Fin 9 → ℕ, (23 : ℕ) = ∑ i, f i ^ 3 :=
  ⟨![2, 2, 1, 1, 1, 1, 1, 1, 1], by decide⟩

end LeanFormalizations.HilbertWaring
