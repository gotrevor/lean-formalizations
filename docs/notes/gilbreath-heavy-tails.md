# Gilbreath's conjecture for random inputs: heavy tails, an i.i.d. dichotomy, continued fractions

*Written by Claude at Trevor Morris's direction.*

**Status: every headline below is proved, with `#print axioms` showing only `propext`, `Classical.choice` and `Quot.sound` (verified 2026-12-07, Lean 4.36.0, Mathlib v4.36.0).  The folder has no `sorry` and no `axiom`.**  Some supporting files also state open problems, as `def … : Prop` nodes that are never assumed by a headline.

Lean: `src/LeanFormalizations/Probability/Gilbreath/` (namespace `LeanFormalizations.Gilbreath`).

## The setting

For a sequence `a₀, a₁, …` of natural numbers, the Gilbreath array has row `0` equal to `a` and each later row equal to the absolute differences of neighbours in the row above:

```
row a 0 j       = a j
row a (i + 1) j = |row a i j − row a i (j + 1)|
diag a i        = row a i 0
```

Gilbreath's conjecture says that for `a` the primes, `diag a i = 1` for every `i ≥ 1`.  Chase, Hunter and Tao study random models of it.  Their Theorem 1.3 (below) says that independent inputs that grow at most like `δ n` and do not concentrate on a 2-separated set have a diagonal that is eventually in `{0, 1}` almost surely.  The results here ask what happens outside that regime: with heavy tails, with i.i.d. inputs, and with the continued-fraction digits of a typical real.

"Escape" below means `diag a i ∉ {0, 1}` for infinitely many `i`.

## Headlines

### T1: heavy-tailed i.i.d. inputs escape

Let `X₀, X₁, …` be i.i.d. natural-valued random variables whose common law has a Gauss–Kuzmin-type tail: for some `c > 0`, `P(X₀ ≥ k) ≥ c / k` for every `k ≥ 1`.  Then almost surely the diagonal escapes.

`heavyTail_diag_escapes_infinitelyOften` (`Statement.lean`).  The Gauss–Kuzmin law satisfies the tail with `c = 1 / (2 log 2)`, and `⌊1 / U⌋` with `U` uniform on `(0, 1]` satisfies it with `c = 1`.

Proof idea: `diag (n+1) ≥ a (n+1) − S n`, where `S n` is the antidiagonal sum, which is independent of `a (n+1)`.  A conditional (Lévy) Borel–Cantelli argument reduces escape to `∑ 1 / (S n + 2) = ∞` almost surely.  That divergence comes from finite-prefix reflection: reversing the prefix `a 0, …, a n` swaps the two boundaries of the triangle, so `S n` has the law of the cumulative diagonal sum.  A spatial zero-one law then turns positive probability into probability one.

### Infinite mean forces escape

If the i.i.d. inputs have infinite mean, that is, `∑ₖ P(X₀ ≥ k) = ∞`, then almost surely the diagonal escapes.  No support condition is needed.

`infiniteMean_diag_escapes_infinitelyOften` (`StatementInfMean.lean`).

### The i.i.d. dichotomy

Let the inputs be i.i.d. with a common law that puts positive mass on two consecutive integers `k` and `k + 1`.  Then the diagonal is almost surely eventually in `{0, 1}` **if and only if** the law has finite mean (`∑ₖ P(X₀ ≥ k) < ∞`).  In probability form, the eventually binary event has probability `1` for finite mean and `0` otherwise.

There are two versions:

* `iid_ae_eventually_binary_iff_finiteMean` (`StatementDichotomy.lean`) takes Chase–Hunter–Tao Theorem 1.3 as the explicit hypothesis `hCHT : CHTTheoremOneThree`.  The finite-mean direction uses it; the infinite-mean direction does not.
* `iid_ae_eventually_binary_iff_finiteMean_unconditional` (`StatementCHT.lean`) has no hypothesis, because `CHTTheoremOneThree` is itself proved here (next section).

`iid_prob_eventually_binary` and `iid_prob_eventually_binary_unconditional` are the probability `0`/`1` forms.

### Chase–Hunter–Tao Theorem 1.3, proved

Source: Chase, Hunter and Tao, *Gilbreath's conjecture: a Cramér random model and a deterministic analysis*, arXiv:2607.08712 (v1), Theorem 1.3, pp. 4–5.  In paraphrase (the exact text is quoted in the `CHT.lean` docstring):

> For every `ε > 0` there exists `δ > 0` such that the following holds.  Let `a₁, a₂, …` be independent random variables with values in the non-negative integers such that (i) almost surely `aₙ ≤ δ n` for all but finitely many `n`, and (ii) for all but finitely many `n`, `P(aₙ ∈ A) ≤ 1 − ε` for every 2-separated set `A ⊂ ℤ`.  Then almost surely the left diagonal of the Gilbreath array takes values in `{0, 1}` after finitely many rows.

`CHTTheoremOneThree` (`CHT.lean`) is the Lean transcription, a `def … : Prop`.  The docstring quotes the theorem and records each indexing choice: `X n` is the paper's `aₙ₊₁`, so (i) reads `X n ≤ δ (n + 1)`, and the paper's rows start at `1`, so the conclusion is about `diag (i + 1)`.  `chtTheoremOneThree` (`TowerStabilization.lean`) proves it, following the tower strategy of the paper's Section 4 and revealing the inputs along the tower's own path (`TowerSkeleton.lean`, `TowerBound.lean`).

What to audit: the transcription of (i), (ii) and the conclusion in `CHTTheoremOneThree`, in particular that the cutoff in (ii) is deterministic and sits outside the quantifier over `A`, and that `δ` is chosen before the probability space.

### The i.i.d. envelope threshold is linear

`IIDEnvelopeEscape g` says that some law on `ℕ` with positive mass at `0` and `1` gives i.i.d. inputs that are almost surely eventually at most `g n`, yet whose diagonal almost surely escapes.

* `iidEnvelopeEscape_superlinear`: for every `h → ∞`, however slowly, `IIDEnvelopeEscape (n ↦ n · h n)` holds.  The law has sparse atoms at positions `t k` with mass about `1 / (4 t k)`: its mean is infinite, yet `∑ P(X > n h n) < ∞`.
* `not_iidEnvelopeEscape_linear`: for every constant `C`, `IIDEnvelopeEscape (n ↦ C n)` fails.  An almost-sure linear envelope forces finite mean by the second Borel–Cantelli lemma, so the dichotomy makes the diagonal eventually binary.  This is stated in universe `0` (`IIDEnvelopeEscape.{0}`, so the probability space is a `Type`), because the counterexample to escape is the canonical product process on `ℕ → ℕ`.

So among i.i.d. laws with positive mass at `0` and `1`, every linear envelope stabilizes the diagonal, with no smallness condition on `C` (CHT needs `δ` small), and every superlinear envelope admits escape.  The atom condition matters: i.i.d. inputs uniform on `{0, 2}` are bounded, yet their diagonal is twice the parity diagonal of fair bits, so it equals `2` infinitely often.

`IIDThreshold.lean`.

### Non-identical inputs: CHT Theorem 1.3 fails at slope one half

CHT remark that they "can only prove that the theorem breaks down once the aₙ grow exponentially" (Remark 4.5, inputs uniform on `{0, …, 2^(n+1)}`).  Linear growth already suffices.

* `exists_independent_halfLinear_escape` (`StatementHalfLinear.lean`) proves `IndependentHalfLinearEscape`: there are independent inputs with `X n ≤ ⌊n/2⌋ + 1` for every `n` and every sample, mass at most `1/2` on every 2-separated set at every index, and a diagonal that escapes almost surely.  Each `X n` is a fair bit added to a deterministic offset, equal to `⌊n/2⌋` at sparse times and `0` elsewhere.
* `not_chtTheoremOneThree_body_of_half_lt`: for `0 < ε ≤ 1/2` and `δ > 1/2`, the body of `CHTTheoremOneThree` at `ε` and `δ`, copied verbatim, is false.  For `ε > 1/2`, hypothesis (ii) cannot hold, because the even and the odd integers are both 2-separated, so every `δ` that Theorem 1.3 can supply for a non-vacuous `ε` satisfies `δ ≤ 1/2`.  This is stated in universe `0` (`Ω : Type`), where the counterexample lives.

The witness is not i.i.d.  For i.i.d. inputs every linear envelope stabilizes (previous section).

### T2: continued-fraction digits of almost every real escape

For Lebesgue-almost-every `x ∈ (0, 1)`, the diagonal of the Gilbreath array of the continued-fraction partial quotients `a₁(x), a₂(x), …` escapes.  In other words, Gilbreath's conjecture fails for the continued-fraction expansion of almost every real.

`cf_diag_escapes_infinitelyOften` (`StatementAE.lean`).  The input sequence is `cfQuot x n`, the `n`-th partial denominator of Mathlib's `GenContFract.of x` (excluding `⌊x⌋`), cast to `ℕ`, and `0` after a rational expansion terminates (`CFQuotDef.lean`).

Proof idea: the digits are not independent, but T1's reflection argument survives with a constant.  Reversing a digit word fixes the continuant, and the cylinder length `1 / (q (q + q'))` with `q' ≤ q` lies within a factor of `2` of `1 / q²`, so a prefix event and its reversal have Lebesgue measures within a factor of `2` (`CFReflection.lean`).  Bounded conditional density of the Gauss map gives a Knopp-type zero-one law for the failure set (`CFZeroOne.lean`), and an exact Lévy criterion turns reciprocal divergence of the antidiagonal sums into escape (`CFLevyCriterion.lean`, `CFReflectionEscape.lean`).

Dependency: the Gauss-map cylinder lengths, digit law and conditional-density bounds come from `NormalNumbersCF`, the mathlib-only continued-fraction sub-package (`cf/`) of [`gotrevor/normal-numbers`](https://github.com/gotrevor/normal-numbers), required in `lakefile.toml` at a fixed commit.

## Trust summary

| Headline | Claim | Trust |
|---|---|---|
| `heavyTail_diag_escapes_infinitelyOften` | T1 | proved, axiom-clean |
| `infiniteMean_diag_escapes_infinitelyOften` | infinite mean ⟹ escape | proved, axiom-clean |
| `iid_ae_eventually_binary_iff_finiteMean` | dichotomy, given `CHTTheoremOneThree` as a hypothesis | proved, axiom-clean; the hypothesis is visible in the signature |
| `chtTheoremOneThree` | CHT Theorem 1.3 | proved, axiom-clean; audit the transcription in `CHT.lean` |
| `iid_ae_eventually_binary_iff_finiteMean_unconditional` | dichotomy, no hypothesis | proved, axiom-clean |
| `iidEnvelopeEscape_superlinear`, `not_iidEnvelopeEscape_linear` | the envelope threshold is linear | proved, axiom-clean |
| `exists_independent_halfLinear_escape`, `not_chtTheoremOneThree_body_of_half_lt` | CHT Theorem 1.3 fails for every `δ > 1/2` | proved, axiom-clean |
| `cf_diag_escapes_infinitelyOften` | T2 | proved, axiom-clean |

`#print axioms`, verified 2026-12-07 (Lean 4.36.0, Mathlib v4.36.0), for each declaration in the table and for `iid_prob_eventually_binary`: `[propext, Classical.choice, Quot.sound]`.  A `sorry` control in the same check printed `[sorryAx]`.

## Open problems stated in the folder

These are `def … : Prop` nodes.  No headline assumes them.

* `AtomRunSafeReciprocalCrux`, `MixedParityAtomRunSafeReciprocalCrux` (`AtomTrials.lean`, `ParityEscape.lean`): failure-path reciprocal estimates from an earlier approach to T1.  Under T1's hypotheses, `mixedParity_atomRunSafe_reciprocal_iff_diag_escapes` shows the second is equivalent to T1's conclusion, so with T1 proved it holds there.
* `PersistentMarginalEscape`, `PersistentBlockEscape` (`SpatialEscape.lean`): finite-window escape probabilities bounded below at late times.
* `GaussComparableUnsafeDivergence` (`UniformCrux.lean`): unsafe-mass divergence for every adapted process whose next-digit law is within a factor of `2` of `1 / (t (t + 1))`.  It would imply T2 and may be strictly stronger.
