/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The input sequence for T2: `cfQuot`

`cfQuot` is part of the T2 statement in `StatementAE.lean`; it lives in its own file so that
`StatementAE.lean` can import the proof of T2 without an import cycle.
-/

namespace LeanFormalizations.Gilbreath

/-- The `n`-th continued-fraction partial quotient of `x`, 0-indexed: `cfQuot x 0 = a₁(x)`,
`cfQuot x 1 = a₂(x)`, ….  These are the partial denominators of Mathlib's
`GenContFract.of x` (the integer part `⌊x⌋` is excluded), cast to `ℕ`.  Once the expansion
terminates (exactly when `x` is rational, a Lebesgue-null set) the value is `0`. -/
noncomputable def cfQuot (x : ℝ) (n : ℕ) : ℕ :=
  match (GenContFract.of x).partDens.get? n with
  | some b => ⌊b⌋₊
  | none => 0

end LeanFormalizations.Gilbreath
