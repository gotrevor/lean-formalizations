/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.Basic
import LeanFormalizations.Probability.Gilbreath.ReflectionEscape

/-!
# Headline statement: heavy-tailed i.i.d. inputs (T1)

Headline names:

* `heavyTail_diag_escapes_infinitelyOften` (T1, this file)
* `infiniteMean_diag_escapes_infinitelyOften` (infinite mean, in `StatementInfMean.lean`)

Context: Chase-Hunter-Tao, *Gilbreath's conjecture: a Cramér random model and a deterministic
analysis* (arXiv 2607.08712), Theorem 1.3: independent `ℕ`-valued inputs with `a n ≤ δ n`
eventually a.s. and no concentration on 2-separated sets have diagonal eventually in `{0, 1}`
a.s.; Remark 4.5: this fails for `a n` uniform on `{0, …, 2^(n+1)}`.  T1 asks for a failure
from a *fixed* heavy-tailed law, i.i.d. - every `a n` has the same distribution, yet
`a n ≤ δ n` eventually fails a.s. (Borel-Cantelli on the tail `c / k`).
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory ProbabilityTheory Filter

/-- **T1 (headline).**  For i.i.d. `ℕ`-valued inputs whose common law has a
Gauss-Kuzmin-type tail `P(a ≥ k) ≥ c / k` for every `k ≥ 1`, almost surely the Gilbreath
diagonal leaves `{0, 1}` infinitely often.

Gauss-Kuzmin satisfies the tail with `c = 1 / (2 log 2)`, since
`log₂ (1 + 1 / k) ≥ 1 / ((k + 1) log 2)`.  The hypotheses are satisfiable, e.g. by
`⌊1 / U⌋` with `U` uniform on `(0, 1]` (`P(a ≥ k) = 1 / k`, `c = 1`).

Proof skeleton: `self_le_diag_add_antidiag` gives
`diag (n+1) ≥ a (n+1) - S n` with `S n` independent of `a (n+1)` (`antidiag_congr`); then a
conditional (Lévy) Borel-Cantelli reduces T1 to `∑ 1 / (S n + 2) = ∞` a.s.  The crux is the
growth of the antidiagonal sums `S n`; it is settled by finite-prefix reflection and a spatial
zero-one law (`heavyTail_diag_escapes_by_reflection`). -/
theorem heavyTail_diag_escapes_infinitelyOften
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (c : ℝ) (hc : 0 < c)
    (htail : ∀ k : ℕ, 1 ≤ k → c / k ≤ μ.real {ω | k ≤ X 0 ω}) :
    ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, diag (fun n => X n ω) i ∉ ({0, 1} : Set ℕ) := by
  exact heavyTail_diag_escapes_by_reflection μ X hX hindep hident c hc htail

end LeanFormalizations.Gilbreath
