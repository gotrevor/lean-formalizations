/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.CHT
import LeanFormalizations.Probability.Gilbreath.ExactHalfSpikeLaw

/-!
# Headline statement: Chase–Hunter–Tao Theorem 1.3 fails at slope one half

Headline names: `IndependentHalfLinearEscape`, `exists_independent_halfLinear_escape`,
`not_chtTheoremOneThree_body_of_half_lt`.

Chase–Hunter–Tao (arXiv:2607.08712, Theorem 1.3) give, for each `ε > 0`, some `δ > 0` such
that independent inputs with `aₙ ≤ δ n` eventually (a.s.) and mass at most `1 − ε` on every
2-separated set have an eventually binary diagonal.  Their Remark 4.5 shows that the envelope
`δ n` cannot be replaced by `2^(n+1)`.  Here independent inputs with the *linear* envelope
`⌊n/2⌋ + 1` and mass at most `1/2` on every 2-separated set escape almost surely.  Hence for
every `ε ∈ (0, 1/2]` the theorem fails for every `δ > 1/2`.  For `ε > 1/2` its hypotheses are
unsatisfiable (the even and the odd integers are both 2-separated), so this covers every
non-vacuous `ε`.

The witness is not i.i.d.: `X n` is a fair bit added to a deterministic offset, equal to
`⌊n/2⌋` at sparse times and `0` elsewhere.  For i.i.d. inputs every linear envelope stabilizes
(`not_iidEnvelopeEscape_linear`).
-/

namespace LeanFormalizations.Gilbreath

open MeasureTheory ProbabilityTheory Filter

noncomputable section

/-- Independent natural-valued inputs with envelope `⌊n/2⌋ + 1` at every index, mass at most
`1/2` on every 2-separated set at every index, and a diagonal that almost surely leaves
`{0, 1}` infinitely often.  Index `n` is the paper's `aₙ₊₁`. -/
def IndependentHalfLinearEscape : Prop :=
  ∃ (μ : Measure (ℕ → Fin 2)) (X : ℕ → (ℕ → Fin 2) → ℕ),
    IsProbabilityMeasure μ ∧
    (∀ n, Measurable (X n)) ∧ iIndepFun X μ ∧
    (∀ n ω, X n ω ≤ n/2 + 1) ∧
    (∀ n (A : Set ℤ), TwoSeparated A →
      μ.real {ω | (X n ω : ℤ) ∈ A} ≤ (1/2 : ℝ)) ∧
    (∀ᵐ ω ∂μ, ∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0,1} : Set ℕ))

/-- **Independent failure at slope one half.**  Fair adjacent pairs `{oₙ, oₙ + 1}`, with
deterministic offsets `oₙ = ⌊n/2⌋` at sparse times and `oₙ = 0` elsewhere, satisfy
`IndependentHalfLinearEscape` on the product of fair bits. -/
theorem exists_independent_halfLinear_escape : IndependentHalfLinearEscape :=
  ⟨fairBits, exactHalfSpikeProcess, inferInstance,
    measurable_exactHalfSpikeProcess, exactHalfSpikeProcess_independent,
    exactHalfSpikeProcess_le, exactHalfSpikeProcess_twoSeparated,
    exactHalfSpikeProcess_ae_frequently_escape⟩

/-- **CHT Theorem 1.3 needs `δ ≤ 1/2`.**  For `0 < ε ≤ 1/2` and `δ > 1/2`, the body of
`CHTTheoremOneThree` at `ε` and `δ`, copied verbatim, fails.  The counterexample lives on
`ℕ → Fin 2`, so the quantifier over probability spaces is stated for `Ω : Type` (universe
`0`), that is, for `CHTTheoremOneThree.{0}`. -/
theorem not_chtTheoremOneThree_body_of_half_lt (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (δ : ℝ) (hδ : 1 / 2 < δ) :
    ¬ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → ℕ),
        (∀ n, Measurable (X n)) → iIndepFun X μ →
        (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (X n ω : ℝ) ≤ δ * (n + 1)) →
        (∀ᶠ n in atTop, ∀ A : Set ℤ, TwoSeparated A →
          μ.real {ω | (X n ω : ℤ) ∈ A} ≤ 1 - ε) →
        ∀ᵐ ω ∂μ, ∀ᶠ i in atTop,
          diag (fun n ↦ X n ω) (i + 1) ∈ ({0, 1} : Set ℕ) := by
  intro h
  have hpos : 0 < δ - 1 / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (δ - 1 / 2))
  have henv : ∀ᵐ ω ∂fairBits, ∀ᶠ n in atTop,
      (exactHalfSpikeProcess n ω : ℝ) ≤ δ * (n + 1) := by
    refine Eventually.of_forall (fun ω ↦ ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : (exactHalfSpikeProcess n ω : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast exactHalfSpikeProcess_le n ω
    have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : 1 < (N : ℝ) * (δ - 1 / 2) := (div_lt_iff₀ hpos).mp hN
    push_cast at h1
    nlinarith
  have hgap : ∀ᶠ n in atTop, ∀ A : Set ℤ, TwoSeparated A →
      fairBits.real {ω | (exactHalfSpikeProcess n ω : ℤ) ∈ A} ≤ 1 - ε :=
    Eventually.of_forall (fun n A hA ↦
      (exactHalfSpikeProcess_twoSeparated n A hA).trans (by linarith))
  have hs := h fairBits exactHalfSpikeProcess measurable_exactHalfSpikeProcess
    exactHalfSpikeProcess_independent henv hgap
  obtain ⟨ω, hω, hf⟩ := (hs.and exactHalfSpikeProcess_ae_frequently_escape).exists
  have hω' : ∀ᶠ n in atTop,
      diag (fun j ↦ exactHalfSpikeProcess j ω) n ∈ ({0, 1} : Set ℕ) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hω
    refine eventually_atTop.mpr ⟨M + 1, fun n hn ↦ ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    exact hM i (by omega)
  exact (hf.and_eventually hω').exists.elim (fun _ h ↦ h.1 h.2)

end

end LeanFormalizations.Gilbreath
