# Gijswijt's sequence: where the first 5 and the first 6 appear

*Written by Claude at Trevor Morris's direction.*

**Status: work in progress.  Both headlines, `first_five_digits` and `first_six_loglog`, are disclosed `sorry`s.**  Their English proofs are below; they are validated by computation but not refereed and not yet formalized.  The full list of `sorry`s is at the end.

Gijswijt's sequence `A = 1, 1, 2, 1, 1, 2, 2, 2, 3, …` (OEIS A090822) appends, at each step, the curling number of the prefix so far: the largest `k` such that the prefix ends in a `k`-th power `Yᵏ`.  The first 3 is at position 9 and the first 4 at position 220 (both checked in Lean by `native_decide`); the first 5 appears around position `10^(10^23)`.

Lean: `src/LeanFormalizations/Combinatorics/Gijswijt/`, namespace `LeanFormalizations.Gijswijt`.  Scripts: `scripts/gijswijt/`.

## 1. The first 5

Write `t(1,5)` for the index of the block `B⁽¹⁾_t` that ends at the first 5 (van de Pol's notation).  Then:

- **`t(1,5) = 418090195952691922788354`**, so the first 5 is at position `β⁽¹⁾(t(1,5)) = ε·2^418090195952691922788353`, where `ε = β⁽¹⁾(t)/2^(t−1)` differs from `ε₁` by less than `2^(−t)`.
- **`ε₁ = 3.486698864383655970235872700702220667…`** (a rigorous interval of width `< 10⁻⁸⁰`).
- The position has exactly **125857689874791897769334 decimal digits**, and its leading digits are **3.27190442232899…**.
- `log₁₀ log₁₀(position) = 23.0998797559841832…`

**Context.**  van de Bult, Gijswijt, Linderman, Sloane and Wilks (JIS 2007, arXiv:math/0602498), p. 19 Remark: *"the tabular construction … predicts that the first 5 will appear at about position ε₁ × 2^418090195952691922788353 … We omit the details."*  The tabular construction needs hand corrections that the authors could not predict, so this was a heuristic.  van de Pol (JIS 2025, arXiv:2209.04657) proved `2^78 ≤ t(1,5) ≤ 2^79 + 1`, i.e. `log₁₀ log₁₀(position) ∈ [22.96, 23.26]`.  New here: the predicted exponent is **exact**, with a proof, plus the exact digit count.

Lean: `first_five_digits` (`FirstFive.lean`) states the digit count.

### Proof sketch

Notation follows van de Pol: `B_t = B⁽²⁾_t`, `S_t = S⁽²⁾_t`, `T_t = S_1⋯S_{t−1}` (a prefix of `A⁽³⁾`), `τ(t) = |T_t|`.

1. **Reduction (van de Pol, Lemmas 5, 9, 16a).**  `t(1,5) − 1` is the number of proper prefixes of `B_80` with curling number 1 (`t(2,5) = 80`).  Every such prefix has the form `B_{u−1}^{a_{u−1}}⋯B_1^{a_1}`, with `a_i ∈ {0,1}`.
2. **Letter model.**  `A⁽²⁾ = ∏_{i≥1} 2·T_{c_i}` with `c_i = 1 + v₃(i)`, by induction from `B_{t+1} = B_t B_t B_t S_t`, and `B_t` ends in `2T_t` (van de Pol Lemma 4).  A candidate prefix is the first `M` letters, where `M` has base-3 digits in `{0,1}`.
3. **Squares in the letter model.**  Look at a square suffix `XX` of the first `M` letters.  Either `X` contains no 2, so `XX` is a suffix of `T_{c_M}` (call this `sq(c_M)`).  Or `X` contains a 2, so `X` ends in the full letter `2T_{c_M}`.  Then the square is described by a letter shift `j` with:
   - (1) `c_{M−2j+i} = c_{M−j+i}` for `0 < i < j`;
   - (2) `c_{M−j} ≥ c_M`, with `W = A⁽³⁾[τ(c_M), τ(c_{M−j}))`;
   - (3) `W` is a suffix of `T_{c_{M−2j}}` (or `W` is empty when `M = 2j`).

   The ruler structure forces `j ∈ {3^e, 2·3^e}`.  If `j = 3^e·k` with `3 ∤ k` and `k ≥ 4`, the window has at least `3^(e+1)` consecutive integers, so it contains a multiple of `3^(e+1)`, which breaks (1).
4. **Defect lemma.**  Let `N(u)` be the number of curling-1 proper prefixes of `B_u`.  Then `N(u+1) = 2N(u) − d(u)`, where `d(u)` counts curling-1 prefixes `Q` of `B_u` for which `B_u·Q` is not curling-1.  Using step 3, the only such `Q` are:
   - `Q = ε`, when `sq(u)` holds;
   - `Q = B_v` (`v < u`), when `¬sq(v)` holds and `T_u` ends in `(S_v⋯S_{u−1})²`.

   Every other shift `j` either reproduces a square of `Q` itself or puts the letter `3^(u−1)`, with valuation `u−1`, inside the window of (1).
5. All inputs to `d(u)` for `u < 80` are read off `A⁽³⁾[0, 343) = B⁽³⁾_5`.  This gives `N(80) = 418090195952691922788353`.

**Validation** (`scripts/gijswijt/`):
- `gij.py selfcheck`: the block construction equals brute-force `A⁽ᵐ⁾` for `m = 1, 2, 3` (Table 6 of van de Bult et al.).
- `gij.py count 2 5` gives 79, so `t(2,5) = 80`.  `count 1 4` gives 6, so `t(1,4) = 7` (first 4 at 220).
- `letters.py 15`: the letter model agrees with brute-force square testing on `A⁽²⁾` for `N(2..15)`.
- `defects_letters.py 21`: the enumerated defects for `u ≤ 20` are exactly the `ε` and `B_v` types.
- `t15.py` computes `N(80)`.  `eps1.py` rebuilds `β⁽¹⁾` from letter-model glue lengths, checks it against direct block generation for `t ≤ 16`, then bounds `ε₁` using van de Pol's inequalities (6)–(7).

Steps 1, 2 and 5 are routine.  Steps 3–4 are new here: checked by the computations above, but not yet refereed or formalized.  They are the natural Lean targets.

## 2. The first 6

`t(m,n)` is the index of the block `B⁽ᵐ⁾_t` that ends at the first `n` in `A⁽ᵐ⁾`.

- `t(4,6) = 6`, and **`t(3,6) = 1022`**.  Brute force agrees: the first 6 of `A⁽⁴⁾` is at position `3908 = β⁽⁴⁾(6) = τ⁽³⁾(1022)`.
- **`t(2,6)` is exact.**  It is a 488-digit integer (`t26` in `FirstSix.lean`, and `scripts/gijswijt/t26.txt`), `≈ 0.974998188015254·3^1021`.
- `t(1,6) − 1 = N₁(t(2,6)) = 2^(t(2,6)−1)·(c₁ − δ)`, with `0 ≤ δ < 2^(−10^487)`.  The level-1 density is **`c₁ = 0.691672208781126153387550369779809983607059…`**
- **Position of the first 6** `= ε·2^(t(1,6)−1)`.  So `log₂ log₂(position) = t(2,6) − 1 + log₂ c₁ + (error far below 10^(−400)) ≈ 1.348356947933927…·10^487`.
- In van de Pol's tower form, `position = 2^2^3^4^α` with **`α = 4.99786729233364543563711953…`**; he proved `α ∈ (4,5)`.  For the first 5 the same `α` is **`3.97109424994965091715…`** (he proved `α ∈ (3,4)`).

Lean: `first_six_loglog` (`FirstSix.lean`) states `⌊log₂ ⌊log₂ P⌋⌋ = t(2,6) − 2` for the 1-indexed position `P`.  Since `log₂ c₁ ≈ −0.53`, this follows from the formula above.  Two finite anchors are checked by `native_decide`: the first 4 of `A⁽²⁾` is at 42, and the first 5 of `A⁽³⁾` is at 343.

### The level-m recurrence (m ≥ 2)

Let `N_m(u)` be the number of proper prefixes of `B⁽ᵐ⁺¹⁾_u` with curling number `≤ m`.  Then

    N_m(1) = 1,   N_m(u+1) = (m+1)·N_m(u) − m·pw_m(u),

where `pw_m(u)` means that the prefix of `A⁽ᵐ⁺²⁾` of length `τ⁽ᵐ⁺¹⁾(u)` ends in an `(m+1)`-th power.  `t(m,n) = N_m(t(m+1,n)) + 1` (van de Pol Lemma 9).

**Proof sketch.**
- Letter model in base `b = m+2`: `A⁽ᵐ⁺¹⁾ = ∏ (m+1)·T_{1+v_b(i)}`.  A candidate prefix is `M` letters, with the base-`b` digits of `M` in `{0..m}`.
- A new `(m+1)`-th power at the end of `B_u^a·Q` (`Q` good, `1 ≤ a ≤ m`) has letter shift `j < b^(u−1)`.
- Any multiple of `b^(u−1)` strictly inside the power's letter range must be a copy end.  Otherwise its partner at distance `j` has the wrong valuation.  Then all `k−1 ≥ 2` copy ends have valuation `u−1`, which forces `b^(u−1) | j`, a contradiction.
- What remains is a power living inside the last `B_u`, which makes `B_u` bad iff `pw_m(u)`.  Or one with `kj = q`.  In that case the copy ends `ij` (`i < b`) have the same valuation as `q`, so `W = ε` and `Q` itself is bad.
- Also, `m+1` never divides `b^(u−1)`, since `gcd(m+1, m+2) = 1`.

**Validation** (`levels.py`, `first6.py`):
- The recurrence matches brute-force counts for `m = 2`, `u ≤ 11` (3, 9, 27, 79, 237, …, 57573), and for `m = 3`, `u ≤ 6` (… 1021).
- `t(2,6)` lies in van de Pol's `[2·3^1020, 3^1021 + 1]`.
- `c₁` is computed from the level-1 defect formula for `w < 360`.  The tail is bounded by `d(w) ≤ w`; the observed maximum of `d(w)` is 2.

The level-m lemma (`m ≥ 2`) and the level-1 defect lemma are new here: computationally validated, not refereed, not formalized.

## 3. The curling number conjecture: a map of the territory

The rest of the directory works on the curling number conjecture (CNC) of Chaffin, Linderman, Sloane and Wilks: every start eventually reaches curling number 1.  None of it proves CNC.  It records what is proved, what is refuted, and which routes are closed.

- **Proved implications** (`CNC.lean`, `Descent.lean`, `Reduction.lean`; Mignosi–Restivo–Salemi enters as a cited hypothesis).  An immortal orbit only appends letters of its start (`immortal_mem_start`), is aperiodic (`immortal_not_eventuallyPeriodic`), needs witnesses of unbounded period (`immortal_long_witnesses`), and infinitely often appends a 2 after a tight square (`immortal_tight_squares`).  CNC holds iff no exact curling power `Yᶜᵘʳˡ` is immortal (`cnc_iff_powerEvent_starts`).
- **Siblings** (`Siblings.lean`).  Each satisfies everything a candidate route uses, so it refutes that route: `A⁽²⁾` (infinite, square-ending), the Fibonacci word (square-ending, fourth-power-free), and lossy codes of the exponent that live far longer than CNC orbits.
- **The universal death funnel** (`Funnel.lean`).  Every `{2,3}` orbit with tail at least 100 that was checked dies through one 123-letter word `funnelU`.  For start lengths 12–22 this is an exhaustive computation (`long_tails_funnel`, a `sorry` citing the script); for the record starts of Chaffin et al. (`n = 48, 68, 76, 77`) it is checked in Lean (`record48_funnel`, `records_68_76_77_funnel`).  It explains their top clump of tail lengths (§4.1).
- **Cube periods and necklaces** (`Rotten.lean`, `CubeSeed.lean`, `BoundedCubes.lean`, `Support.lean`, `SeamDescent.lean`).  A reduction of Conjecture 22 of Chaffin et al. to a cube-seed classification, which is then refuted (`not_cubeSeedConjecture`), and a necklace ladder of root periods `4 → 21 → 114 → 621 → 3384 → 18441` that rules out any uniform bound of 21 on far-out cube periods (`not_boundedCubes_21`).
- **Closed routes** (`Maze.lean`).  One row per route walked and closed, each citing the declarations its verdict rests on.

Statements marked *believed* in the docstrings are supported by the exhaustive or sampled computations they cite, and are `sorry`s in Lean.

## Trust notes

Many finite facts are checked by `native_decide`, which trusts the compiler as well as the kernel (each use adds a `…native_decide.ax_…` axiom to the footprint).  Some numerical facts are too long for `native_decide`; they are `sorry`s whose docstrings cite the script and the range that was checked.

## Disclosed `sorry`s

38 declarations are `sorry`.  Each docstring says whether it is believed on computational evidence, has an English proof, or was proved by hand.

| File | Declarations that are `sorry` |
|---|---|
| `BoundedCubes.lean` | `ladder621_selfGen`, `ladderStart197_orbit`, `ladderStart294_orbit`, `ladderWord_selfGen_three_to_five`, `ext_ladder621`, `ext_ladder3384`, `ext_ladder18441`, `ladder18441_selfGen`, `sibling621_selfGen`, `sibling621_noGap` |
| `CNC.lean` | `relaxedCount_exponential`, `cubeFree_squareEnding_finite`, `squareEnding_exponentThree_exists`, `squareEnding_exponentThree_period7`, `squareEnding_exponentThree_period6_finite`, `lossy001_long_tail` |
| `Chains.lean` | `powerStart_rootDepth_le_three`, `longUpBreak_isCube`, `lossy_junction_leftExt_agree`, `lossy_ladder_dies_at_cap` |
| `Descent.lean` | `powerStarts_mortal` |
| `FirstFive.lean` | `first_five_digits` |
| `FirstSix.lean` | `first_six_loglog` |
| `Funnel.lean` | `funnel_entry_iff_three_fifteen`, `long_tails_funnel`, `allStarts_rootDepth_le_three`, `long_tails_funnel_three`, `fourteen_death_windows`, `deathWindows_all_lengths`, `funnel_opening_never_generated` |
| `Reduction.lean` | `noThreeRelaxation` |
| `Rotten.lean` | `never_doublyActive`, `aliveDoublyActive_periods_ge_eighteen`, `no_reduced_configuration`, `reduced_no_later_two_power` |
| `SeamDescent.lean` | `threeEvent_noReturn_le_eighteen` |
| `Siblings.lean` | `abc_witness` |
| `Support.lean` | `no_short_start_cube114` |

`#print axioms`, verified 2026-12-07 (Lean 4.36.0, Mathlib v4.36.0):

| Declaration | Axioms |
|---|---|
| `first_five_digits` | `propext`, `Classical.choice`, `Quot.sound`, **`sorryAx`** |
| `first_six_loglog` | `propext`, `Quot.sound`, **`sorryAx`** |
| `first_four`, `first_five_A3` | `propext`, `Quot.sound` (+ `Classical.choice`), plus one `native_decide` axiom each |
| `cnc_iff_powerEvent_starts`, `immortal_not_eventuallyPeriodic`, `immortal_tight_squares` | `propext`, `Classical.choice`, `Quot.sound` |
| `not_cubeSeedConjecture`, `not_boundedCubes_21` | `propext`, `Classical.choice`, `Quot.sound`, plus one `native_decide` axiom each |

