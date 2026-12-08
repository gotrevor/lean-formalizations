/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Certificate

/-!
# Kernel-checked certificates

Each `spec_*_ok` is `Spec.ok = true` decided by the kernel (`decide +kernel`); the exact values
are mirrored in `scripts/covering-smooth235/lean_mirror.py`.
-/

namespace LeanFormalizations.CoveringSmooth235

/-! ## Specs -/

/-- HKLT Thm 1.12 control: `K = 10`, no caps, `δ = 3/10` (`1597/1666`). -/
def spec_1_12 : Spec := ⟨10, none, none, none, [], 3 / 10⟩

theorem spec_1_12_ok : spec_1_12.ok = true := by decide +kernel

/-! ### Certificates (bounds as in `Statement.lean`; see `lean_mirror.py`) -/

/-- `K = 9`, `c ≤ 1`, `δ = 2/5`: `13/15`. -/
def spec_25 : Spec := ⟨9, none, none, some 1, [], 2 / 5⟩
/-- `K = 9`, `b ≤ 2`: `695/784`. -/
def spec_27 : Spec := ⟨9, none, some 2, none, [], 3 / 10⟩
/-- `K = 9`, `a ≤ 4`: `961/1050`. -/
def spec_32 : Spec := ⟨9, some 4, none, none, [], 3 / 10⟩
/-- `K = 9`, `a ≤ 5`: `1999/2030`. -/
def spec_64 : Spec := ⟨9, some 5, none, none, [], 3 / 10⟩
/-- `K = 9`, `b ≤ 3`: `1126/1127` (with the truncation at `4`: `0.99959 < 1`). -/
def spec_81 : Spec := ⟨9, none, some 3, none, [], 3 / 10⟩
/-- `K = 9`, `b ≤ 4, c ≤ 2`: `1427/1428`. -/
def spec_b4c2 : Spec := ⟨9, none, some 4, some 2, [], 7 / 25⟩
/-- `K = 9`, `a ≤ 6, c ≤ 2`: `56/57`. -/
def spec_a6c2 : Spec := ⟨9, some 6, none, some 2, [], 7 / 25⟩
/-- `K = 9`, caps `(7, 7, 2)`: `205971/205999`. -/
def spec_772 : Spec := ⟨9, some 7, some 7, some 2, [], 7 / 25⟩
/-- `K = 9`, caps `(6, 4, 4)`: `141473/141474`. -/
def spec_644 : Spec := ⟨9, some 6, some 4, some 4, [], 187 / 625⟩
/-- `K = 9`, modulus `d` deleted, no caps. -/
def spec_drop (d : ℕ) : Spec := ⟨9, none, none, none, [d], 3 / 10⟩
/-- `K = 8`, caps `(∞, 2, 2)`: `71/72`. -/
def spec_K8a : Spec := ⟨8, none, some 2, some 2, [], 7 / 25⟩
/-- `K = 8`, caps `(8, ∞, 1)`: `8654/8685`. -/
def spec_K8b : Spec := ⟨8, some 8, none, some 1, [], 2 / 5⟩

theorem spec_25_ok : spec_25.ok = true := by decide +kernel
theorem spec_27_ok : spec_27.ok = true := by decide +kernel
theorem spec_32_ok : spec_32.ok = true := by decide +kernel
theorem spec_64_ok : spec_64.ok = true := by decide +kernel
theorem spec_81_ok : spec_81.ok = true := by decide +kernel
theorem spec_b4c2_ok : spec_b4c2.ok = true := by decide +kernel
theorem spec_a6c2_ok : spec_a6c2.ok = true := by decide +kernel
theorem spec_772_ok : spec_772.ok = true := by decide +kernel
theorem spec_644_ok : spec_644.ok = true := by decide +kernel
theorem spec_drop9_ok : (spec_drop 9).ok = true := by decide +kernel
theorem spec_drop10_ok : (spec_drop 10).ok = true := by decide +kernel
theorem spec_drop12_ok : (spec_drop 12).ok = true := by decide +kernel
theorem spec_drop15_ok : (spec_drop 15).ok = true := by decide +kernel
theorem spec_drop16_ok : (spec_drop 16).ok = true := by decide +kernel
theorem spec_drop18_ok : (spec_drop 18).ok = true := by decide +kernel
theorem spec_drop20_ok : (spec_drop 20).ok = true := by decide +kernel
theorem spec_drop30_ok : (spec_drop 30).ok = true := by decide +kernel
theorem spec_K8a_ok : spec_K8a.ok = true := by decide +kernel
theorem spec_K8b_ok : spec_K8b.ok = true := by decide +kernel

end LeanFormalizations.CoveringSmooth235
