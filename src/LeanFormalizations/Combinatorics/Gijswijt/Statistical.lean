/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CNC

/-!
# Statistical CNC: the Tao-style rung below the conjecture (PARKED)

Parked: the goal is a deterministic answer, so this rung waits until the deterministic routes are
exhausted.  Kept only as a stated node.

The comparison is with Collatz.  Tao (2019) proved almost all Collatz orbits
attain almost bounded values without touching the conjecture.  The CNC analogue: among `{2,3}`
starts of length `n`, the fraction surviving `t` steps converges as `n → ∞` to some `p t`, and
`p t → 0`.

Data (`scripts/gijswijt/survival.py`, exhaustive for `n ≤ 24`): survival fractions are nondecreasing in
`n` and converge; at `n = 24`, by `t`: `0.595` (1), `0.391` (2), `0.173` (4), `0.034` (8),
`0.018` (16–32), `0.0007` (64), `0.0006` (100).  The plateaus are Chaffin–Sloane's tail clumps.

Neither statement implies the other: an immortal start could have density zero among its
extensions, and mortal starts could have unboundedly long tails on a positive fraction.
-/

namespace LeanFormalizations.Gijswijt

/-- The `{2,3}` start of length `n` coded by `c` (bit `i` of `c` picks letter `i`). -/
def start23 (n c : ℕ) : List ℕ := (List.range n).map fun i => 2 + c / 2 ^ i % 2

/-- The start survives `t` curling steps without appending a `1`. -/
def Survives (S : List ℕ) (t : ℕ) : Prop := ∀ j < t, curl (ext S j) ≠ 1

instance (S : List ℕ) (t : ℕ) : Decidable (Survives S t) := by
  unfold Survives; infer_instance

/-- Number of length-`n` `{2,3}` starts surviving `t` steps. -/
def survCount (n t : ℕ) : ℕ := ((List.range (2 ^ n)).filter fun c => Survives (start23 n c) t).length

/-- **Statistical CNC** (open; the Tao-analogue node).  For every `ε > 0` some `t` makes the
surviving fraction at most `ε`, uniformly in `n`. -/
def StatisticalCNC : Prop :=
  ∀ ε > (0 : ℝ), ∃ t, ∀ n, (survCount n t : ℝ) ≤ ε * 2 ^ n

end LeanFormalizations.Gijswijt
