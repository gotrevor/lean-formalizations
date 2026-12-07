/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CNC

/-!
# Potential functions: two naive local budgets fail

The Goodstein idea is a quantity that pays for the orbit's remaining life.  Two natural local
candidates fail on power-start orbits (`scripts/gijswijt/fuel.py`, `scripts/gijswijt/fuel_lrs.py`, `|Y| ≤ 14–16`):

- **Largest live square period.**  At period 1, remaining life reaches 116 steps.
- **Longest repeated suffix** (the memory being replayed).  At length 2, remaining life reaches
  59, at length 5 it reaches 118, and for lengths 25–42 life *falls* as the suffix grows
  (`L + R ≈ 102`).  So the long repeated suffix is the start's own repetition running out, not fuel.

These are finite witnesses, so they refute only budgets that are too small at the witnessed
values (any `f` with `f(1) < 116` for the largest live square, `f(2) < 59` for the repeated
suffix).  They do not show that no function of the local state bounds remaining life: on these
orbits life is capped near 120 anyway, so a constant bound is consistent with the data.  Refuting
local potentials in general would need an unbounded family, or a non-descent argument (the same
local value recurring where a potential would have to strictly decrease); neither is here.
-/

namespace LeanFormalizations.Gijswijt

/-- The block of the witness power start `Y³` (`|Y| = 13`). -/
def fuelY : List ℕ := [2, 2, 3, 2, 3, 2, 2, 2, 3, 2, 2, 3, 2]

/-- **Kill: life is not paid for by the largest live square.**  Three steps into the orbit of
`fuelY³`, the prefix (length 42) ends in no square of period `≥ 2`, yet it survives through step
118 and dies at step 119. -/
theorem fuel_not_largest_square :
    (∀ p ∈ List.range' 2 20,
      ((ext (List.replicate 3 fuelY).flatten 3).drop (42 - 2 * p)).take p ≠
        (ext (List.replicate 3 fuelY).flatten 3).drop (42 - p)) ∧
    (∀ n ∈ List.range 119, curl (ext (List.replicate 3 fuelY).flatten n) ≠ 1) ∧
    curl (ext (List.replicate 3 fuelY).flatten 119) = 1 := by
  native_decide

end LeanFormalizations.Gijswijt
