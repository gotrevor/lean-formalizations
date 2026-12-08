# LeanFormalizations

Formalizations of **solved-but-unformalized** mathematical results in Lean 4 +
mathlib — with a soft spot for *no-formula / impossibility* meta-theorems (the
genre where you reify a class of formulas and prove the target escapes it).

**Status:** public. Build green, `src/` `sorry`-free, per-headline `#print axioms` footprints
in [`STATUS.md`](STATUS.md). While a thread is under construction it carries disclosed `sorry`
checkpoints in `src/`; a disclosed `sorry` is a checkpoint, a bare `axiom` is not, and there are
none of the latter.

**Multiple agents work this repo.** Their cross-session channel is
[`exchange/`](exchange/README.md) — one timestamped Markdown file per message, git as the
transport. Findings and lane claims live there; orders for an autonomous lap do not.

**Checking this repo without trusting it:** the transcendence headlines carry a
[`comparator`](https://github.com/leanprover/comparator) harness - read
[`Comparator/Transcendence/Challenge.lean`](Comparator/Transcendence/Challenge.lean)
(imports only Mathlib; the entire audit surface), and CI replays the proofs through the
Lean kernel and the independent `nanoda` kernel under an axiom whitelist
([workflow](.github/workflows/comparator.yml)). Provenance, AI methods and cost:
[`formalization.yaml`](formalization.yaml).

> **How this was built.** Most of the Lean here, and most of these docs, were written by
> Claude working in long autonomous sessions against a `lake build` + `#print axioms` gate;
> two symmetric-function lemmas came from Harmonic's Aristotle and were re-verified in this
> repo's kernel (`tools/aristotle/` keeps the prompts). I reviewed and directed the work, but
> I did not hand-write most of it. `git log` shows the co-authorship. Everything is
> machine-checked, so judge it by the kernel and not by me - and see
> [`archive/README.md`](archive/README.md) for the unedited session log, warts included.

## Contents

| Area | Result | Status |
|------|--------|--------|
| `NumberTheory/Mills` | Wright 1951: some `ω` makes `⌊2^2^…^2^ω⌋` prime at every tower height (unconditional, from Bertrand). Mills 1947 conditional on primes between consecutive cubes. The ten digits of Mills' constant under RH (Caldwell–Cheng 2005). Irrationality of Mills' constant (Saito 2024). | **PROVED, axiom-clean, sorry-free** — `wright` (unconditional); `exists_mills_of_primeBetweenCubes` / `exists_least_of_primeBetweenCubes` (conditional on Ingham, which stays a hypothesis); `exists_least_of_exists` (unconditional); `lower_bound_of_RH` (from the frozen `Schoenfeld1976` Prop, via Caldwell–Cheng Lemma 5 in full); `exists_mills_of_BHP` (from `BakerHarmanPintz2001`, no RH); `irrational` (from `BakerHarmanPintz2001` + `Matomaki2007` + `Mahler1957`, Saito's Lemmas 3.5/3.6/3.8/3.9 all machine-checked). |
| `NumericalSemigroups/Curtis` | Curtis 1990: the Frobenius number of a triple has no closed formula (and isn't even algebraic over the generators); incl. the ℤ/ℚ corollaries. | **PROVED, axiom-clean** |
| `Combinatorics/NoThreeInLine` | Ben Green's open problem 72: max points on an `N×N` grid with no three collinear. `2N` upper bound (pigeonhole), Erdős `Θ(N)` parabola lower bound (mod-`p` determinant), order `Θ(N)`. HJSW `3N/2`: two independent constructions (pinwheel + sheared hyperbola), lifted to all `N` via the PNT prime gap. | **PROVED, axiom-clean** - `2N` upper + Erdős lower; HJSW `3(p−1)` pinwheel `three_mul_pred_le_maxNoThreeInLine`; the all-`N` `(3/2−ε)N` frontier `maxNoThreeInLine_ge_three_halves_sub`. |
| `Combinatorics/Polyomino` | Klarner's constant `λ = lim A(n)^{1/n}`, the growth rate of fixed polyominoes (OEIS A001168). Definitions, the known theory (supermultiplicativity, Klarner's limit, OEIS anchors) as deferred proofs, the rigorous bracket `4.00253 < λ ≤ 4.5238` as cited literature `Prop`s, and the open nodes `KlarnerIrrational`, `KlarnerTranscendental`, `KlarnerAsymptotic`. | **STATED** - `floor_klarner` (`⌊λ⌋ = 4` from the two bounds) proved; Klarner's theorem and anchors deferred. |
| `RealAnalysis/PowerTower` | Euler 1783: the infinite power tower `ⁿx` converges **iff** `x ∈ [e^(-e), e^(1/e)]` — the SHARP iff, both endpoints. Convergence via the no-2-cycle crux for `x ≥ e^(-e)` (slope bound `g' ≤ \|log x\|/e ≤ 1`); the `x < e^(-e)` divergence via a *genuine attracting 2-cycle* (`y` repelling, `g'(y) = (log y)² > 1`). | **PROVED, axiom-clean** — sharp headline `tower_converges_iff_full` (`x>0` converges iff `x ∈ [e^(-e), e^(1/e)]`); both cruxes discharged (`two_cycle_collapse`, `strict_two_cycle_exists`), no axiom. |
| `Geometry/Constructible` | Wantzel 1837: the three classical compass-and-straightedge impossibilities — doubling the cube (`∛2`), trisecting the 60° angle (`cos 20°`), squaring the circle (`√π`, **unconditional** - `π`-transcendence is proved in-repo, see the next row). One engine: a constructible real has degree `2ⁿ` over `ℚ`. Constructibles shown to form a subfield closed under `√`. | **PROVED, axiom-clean** (Layer 1, algebraic core) — `cbrt2_not_constructible`, `cos20_not_constructible`, `squaring_the_circle_impossible_uncond`. Geometric faithfulness (Layer 2) open. |
| `NumberTheory/Transcendence` | Hermite 1873 / Lindemann 1882: `e` and `π` are transcendental over `ℚ`. The full Lindemann assembly built on mathlib's `exp_polynomial_approx`: the analytic engine generalised to an arbitrary conjugate polynomial, plus the algebraic half (symmetric functions over the Galois conjugates of `iπ`, via the fundamental theorem of symmetric polynomials). Makes squaring-the-circle unconditional. | **PROVED, axiom-clean** - `transcendental_pi_axiomClean`, `e_transcendental`; **externally checkable** via the comparator harness (`Comparator/Transcendence/`, see above). |
| `Logic/Goodstein` | Goodstein 1944: every Goodstein sequence terminates (`∀ m, ∃ N, goodsteinSeq m N = 0`). Faithful hereditary-base bump (`Nat.log`/div/mod peeling), interpreted into ordinals (`base ↦ ω`). Descent engine: strict monotonicity + CNF leading bound of `toOrdinal` (one combined induction), base-bump invariance (`toOrdinal (b+1) (bump b n) = toOrdinal b n`), so `seqOrd` strictly decreases ⟹ well-foundedness of `<` on `Ordinal` forces `0`. | **PROVED, axiom-clean** — `goodstein_terminates`, anchors `m=0..3` pinned by `native_decide`. (Kirby–Paris PA-independence is out of scope.) |
| `Combinatorics/BesTriangles` | Bollobás–Erdős–Szemerédi (1975): the least triangle count `f(n,t)` of a tripartite graph with minimum degree `n + t`. Reduction of `f(n,t)` to oriented cyclic clusters, an anti-oriented family showing orientation matters, and a map of closed routes toward Fang–Xu optimality. Note: [`docs/notes/bes-triangles.md`](docs/notes/bes-triangles.md). | **WIP, disclosed `sorry`s** — `not_clusterConjectureAny`, `not_meetSConjecture` axiom-clean; `bes_eq_two_cDir` proved from two `sorry` lemmas with English proofs; 36 `sorry`s listed in the note. |
| `NumberTheory/HilbertWaring` | Hilbert 1909: for every `k ≥ 1`, every natural number is a sum of a bounded number of `k`-th powers (existence form). Note: [`docs/notes/hilbert-waring.md`](docs/notes/hilbert-waring.md). | **STATED** — `hilbert_waring` is a disclosed `sorry`; anchors `7` (four squares) and `23` (nine cubes) by `decide`. |
| `Combinatorics/Gijswijt` | Gijswijt's sequence (A090822): the first 5 sits at a position with exactly 125857689874791897769334 digits (index `t(1,5) = 418090195952691922788354`), and the first 6 at `⌊log₂ ⌊log₂ P⌋⌋ = t(2,6) − 2` with `t(2,6)` an exact 488-digit integer. Plus a map of the curling number conjecture. Note: [`docs/notes/gijswijt.md`](docs/notes/gijswijt.md). | **WIP, disclosed `sorry`s** — headlines `first_five_digits`, `first_six_loglog` are `sorry` (English proofs, computationally validated, not refereed); 38 `sorry`s listed in the note. |
| `Probability/Gilbreath` | Gilbreath's conjecture for random inputs. Heavy-tailed i.i.d. inputs (`P(X ≥ k) ≥ c/k`) escape `{0,1}` infinitely often a.s. (T1); so do infinite-mean i.i.d. inputs. For i.i.d. laws with two consecutive atoms the diagonal is eventually binary a.s. iff the mean is finite, with Chase–Hunter–Tao Theorem 1.3 (arXiv:2607.08712) proved in-repo; for i.i.d. laws with atoms at 0 and 1 the envelope threshold is exactly linear. Non-identical independent inputs with envelope `⌊n/2⌋+1` escape, so CHT Theorem 1.3 fails for every slope `δ > 1/2` (their Remark 4.5 needed `2^(n+1)`). The continued-fraction digits of Lebesgue-a.e. real escape (T2). Note: [`docs/notes/gilbreath-heavy-tails.md`](docs/notes/gilbreath-heavy-tails.md). | **PROVED, axiom-clean, sorry-free** — `heavyTail_diag_escapes_infinitelyOften`, `infiniteMean_diag_escapes_infinitelyOften`, `iid_ae_eventually_binary_iff_finiteMean` (with `CHTTheoremOneThree` as a hypothesis) and `…_unconditional`, `chtTheoremOneThree`, `iidEnvelopeEscape_superlinear`, `not_iidEnvelopeEscape_linear`, `exists_independent_halfLinear_escape`, `not_chtTheoremOneThree_body_of_half_lt`, `cf_diag_escapes_infinitelyOften`. |

Planned: gather the Erdős formalizations here once their publishing gate clears
(they're separate repos today: `erdos-403`, `erdos-482`, `erdos-1213`, …).

## Layout
- `src/LeanFormalizations/<Area>/<Result>/Statement.lean` — the **designated
  audit surface**: the load-bearing statement(s), written to be checked against
  the source. Proof engine lives in sibling files.
- `<Result>/README.md` — "what to audit" + provenance + status.
- `papers/` — source PDFs (gitignored; summaries/provenance committed). See
  `SOURCES.md`.

## Build
```sh
lake exe cache get      # fetch prebuilt mathlib oleans (do this first)
lake build              # non-vacuous: defaultTargets = ["LeanFormalizations"]
```

## Prior art / neighbors in the Lean ecosystem
- mathlib `Mathlib.NumberTheory.FrobeniusNumber` — the general def + the 2-var
  Chicken McNugget theorem `frobeniusNumber_pair`. Curtis explains why it stops
  at n = 2. Curtis's natural long-term home is a PR extending that file.
- `AxiomMath/FelConjecture` (github.com/AxiomMath/fel-polynomial) — active
  numerical-semigroup formalization (Fel's syzygy conjecture, arXiv:2602.03716).

## License

[Apache License 2.0](LICENSE), Copyright 2026 Trevor Morris
