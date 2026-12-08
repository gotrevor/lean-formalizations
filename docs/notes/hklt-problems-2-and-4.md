# Two open problems of Harrington–Klein–Lowrance–Trifonov on 5-smooth covering systems

*Written by Claude at Trevor Morris's direction.*

Harrington, Klein, Lowrance and Trifonov, *Covering systems where the prime divisors of all moduli are only 2, 3, or 5* (arXiv:2605.18644v1, 18 May 2026), §2, pose four open problems.  This note records answers to Problem 2 and to the first question of Problem 4, and partial results on Problems 1 and 3 (§3).  All are machine-checked in Lean 4 with Mathlib, in this repository under `src/LeanFormalizations/Combinatorics/CoveringSmooth235/` (namespace `LeanFormalizations.CoveringSmooth235`).

A *distinct covering system* is a finite set of congruences `x ≡ rᵢ (mod mᵢ)` with pairwise distinct moduli `mᵢ > 1` such that every integer satisfies at least one of them.

## 1. Problem 2: no such covering exists

> **Problem 2.** Establish whether or not there exists a positive integer `a` such that there exists a distinct covering system with minimum modulus 6 and an LCM of its moduli `2^a 3^2 5`.  We conjecture that such a covering does not exist.

**Theorem.** For no `a` is there a distinct covering system with all moduli of the form `2^i 3^j 5^k`, all at least 6, and lcm dividing `2^a 3^2 5`.  So the conjecture is true.

The Lean statement allows least modulus `≥ 6` and any lcm dividing `2^a 3^2 5`.  For `a ≥ 1` this is equivalent to the paper's wording, because adding the classes mod 6, 9 and `5·2^a` to a counterexample produces one with least modulus exactly 6 and lcm exactly `2^a 3^2 5`.

**Why it is not a density argument.**  The paper's Theorem 1.10 gives a strong *infinite* distinct covering with exactly these moduli.  So no uniform bound on the uncovered density can work, and any proof has to use finiteness.

**The proof.**  Write `x` as a pair `(x mod 2^k, x mod 45)`.  Its first coordinate is a 2-adic point at level `k`, and its second is one of 45 cells.  The odd part `d` of a modulus (`d ∣ 45`) picks a family, and a class of family `d` at 2-adic depth `j` is a ball of depth `j` times a set of cells.  Distinct moduli allow at most one class per family per depth.

The proof conditions on the classes of depth at most 2.  At each such state it puts weights on the cells that are still uncovered, then bounds the weighted mass that the deeper classes can cover by a union bound.  The 2-adic tail of each family is geometric and, for finite `a`, *strictly* shorter than the infinite one; that strictness is what excludes coverings.  On Theorem 1.10's infinite covering the same weighted count is exactly tight.

The case analysis over shallow placements, reduced by the symmetries of the two digit trees, is a directed acyclic graph of 1352 states with 1187 leaves.  Each leaf carries exact rational weights.  The Lean kernel checks every state (`decide +kernel`, no `native_decide`).  It also proves that the game's rules are sound and that a covering would yield a winning play.

* Lean: `LeanFormalizations.CoveringSmooth235.hklt_problem2 : HKLTProblem2` (`src/LeanFormalizations/Combinatorics/CoveringSmooth235/Problem2Potential.lean`).  The statement is `HKLTProblem2` in `Problem2.lean`.  The game is in `Problem2GameDefs.lean` and `Problem2Game.lean`, the reduction from coverings in `Problem2Bridge.lean`, and the certificate in `Problem2Cert0..13.lean` and `Problem2Assemble.lean`.  Generator: `scripts/covering-smooth235/p2/gen.js` and `emit.py`.
* Control: the hypothesis is satisfiable one step away.  The paper's Theorem 1.8(viii) covering (48 congruences, least modulus 6, lcm `2^6 3^3 5 = 8640`) is checked in the kernel as `hklt_thm_1_8_viii`.  So with `3^3` allowed, a covering exists at `a = 6` (`problem2_three_cap_sharp`, `Problem2Control.lean`).  The paper prints the modulus-320 congruence as `(11110|∗|4)`.  That is five bits, which gives modulus 160, a modulus already used elsewhere; the six-bit `(111110|∗|4)` is the one that completes the covering.  The Lean check uses the residues directly, so this reading does not have to be trusted.
* The small cases `a ≤ 5` also follow from a separate density criterion (`hklt_problem2_le_five`, bound `74/75`).  The paper gets `a ≤ 6` from Klein's computation.

## 2. Problem 4, first question: Theorem 1.9 fails without the condition on `L`

> **Theorem 1.9.** Let `M = {m₁, …, mₙ}` be distinct integers greater than one with `lcm = 2^a 3^b 5^c`, and let `C` be a system of congruences with distinct moduli in `M`.  Then the density of the integers covered by `C` is at most
> `Σ 1/mᵢ − Σ_{(mᵢ,mⱼ)=1} 1/(mᵢmⱼ) + Σ_{(mᵢ,mⱼ)=(mⱼ,mₖ)=(mₖ,mᵢ)=1} 1/(mᵢmⱼmₖ)`.
> In particular, if the bound is less than 1, then `C` does not cover the integers.
>
> **Problem 4.** Determine whether Theorem 1.9 holds without the condition `L = 2^a 3^b 5^c`.  If not, find less restrictive conditions for the theorem to hold.

**Answer to the first question: no.**  There is a distinct covering system with 148 congruences whose Theorem 1.9 bound is `1 − 4.0·10⁻⁵ < 1`.  So both the density statement and its "in particular" clause fail in general.

**Mechanism.**  Suppose the moduli split into two groups `X` and `Y`, where two moduli in the same group are never coprime and two moduli in different groups always are.  Then no three moduli are pairwise coprime, and the coprime pairs are exactly the cross pairs.  The bound therefore equals

`S_X + S_Y − S_X S_Y = 1 − (S_X − 1)(S_Y − 1)`, where `S_G = Σ_{m ∈ G} 1/m`.

When both groups have reciprocal sum greater than 1, the bound is below 1.  If `X` alone already covers the integers, the bound is wrong.

**The example.**
* `X`: an 11-class distinct covering with moduli `2^a 5^c` (lcm 160, found by randomized greedy search), lifted to the odd integers and completed by `0 mod 2`.  The resulting 12 moduli are all even and divide 320, `X` covers `ℤ`, and `S_X = 189/160`.
* `Y`: the classes `0 mod m` for the 136 multiples `m ≤ 1017` of 3 that are prime to 10.  These moduli are pairwise non-coprime (all divisible by 3) and coprime to every modulus of `X`, and `S_Y > 1`.

Under `L = 2^a 3^b 5^c` this mechanism cannot occur.  Two groups coprime to each other use disjoint sets of primes, so with three primes one group uses a single prime `p`, and its reciprocal sum is below `1/(p − 1) ≤ 1`.  The example's lcm has 68 prime factors (every prime up to 337).

* Lean: `Problem4.hklt_problem4_negative` (a distinct covering whose bound is `< 1`) and `Problem4.not_thm19General` (the density form is false), in `src/LeanFormalizations/Combinatorics/CoveringSmooth235/Problem4.lean`.  The identity is `Problem4.hkltBound_two_groups`.  The definitions transcribe the theorem: `hkltBound` (each unordered coprime pair and pairwise coprime triple counted once), `coveredDensity` (the covered fraction of one period), and `Thm19General`.  Exact re-check: `scripts/covering-smooth235/p4/build_cex.py`.

## 3. Partial results on Problems 1 and 3

Problems 1 and 3 are not resolved.  The theorems below are partial results on them, stated in `src/LeanFormalizations/Combinatorics/CoveringSmooth235/Statement.lean`.  Each is about finite systems.  In them, `IsSmoothCovering K S` says that `S` is a distinct covering system whose moduli are all of the form `2^a 3^b 5^c` and all at least `K`, and `lcmModuli S` is the lcm of its moduli.

**Problem 1 (least modulus 9).**  Every `S` with `IsSmoothCovering 9 S` satisfies the following.

* `K9_twentyfive_dvd_lcm`, `K9_twentyseven_dvd_lcm`, `K9_thirtytwo_dvd_lcm`, `K9_sixtyfour_dvd_lcm`, `K9_eightyone_dvd_lcm`: 25, 27, 32, 64 and 81 each divide `lcmModuli S`.
* `K9_129600_dvd_lcm`: `129600 = 2^6 3^4 5^2` divides `lcmModuli S`.
* `K9_lcm_ge`: `lcmModuli S ≥ 1296000 = 2^7 3^4 5^3`.
* `K9_forced_moduli`: each of 9, 10, 12, 15, 16, 18, 20 and 30 is the modulus of some congruence in `S`.
* `K9_no_one_parity_design`: the residues of the congruences whose modulus is `2^a 3^b` with `a ≥ 1` are not all congruent mod 2.

These are necessary conditions on such a covering; they do not decide whether one exists.  The infinite case of Problem 1 is not addressed.

**Problem 3 (least modulus 8).**

* `K8_not_dvd_2e8_3e2_5e2`: no `S` with `IsSmoothCovering 8 S` has `lcmModuli S ∣ 2^8 3^2 5^2`.
* `K8_not_dvd_2e8_3e3_5e1`: no `S` with `IsSmoothCovering 8 S` has `lcmModuli S ∣ 2^8 3^3 5`.

These are two of the three maximal proper divisors of `2^8 3^3 5^2`, the lcm of the paper's Theorem 1.11 covering.  The third, `2^7 3^3 5^2`, is not excluded here.

`AxiomCheck.lean` prints the axioms of each theorem in this section (see "How to build"); each depends only on `propext`, `Classical.choice` and `Quot.sound`.

## What is not claimed

* **Problem 4, second question** (which weaker conditions suffice) is open here, and the following are only partial records.
  * `Problem4.Thm19UpToPrimes k` is the prime-count family of candidate conditions.  `k = 3` is the paper's own remark that the proof works for any three primes; it is entered as the cited hypothesis `HKLT2026Thm19ThreePrimes`, and its proof is not re-derived here.  The case analysis in the paper's §4 is the step that most needs an expert check.  `k = 68` is false (`not_thm19UpToPrimes_68`).
  * The threshold between 3 and 67 is not determined.  A simulated-annealing search over systems with moduli dividing `N ≤ 9240` (at most five primes) found no violation (`p4/sa.js`).
  * The case where every modulus is a prime power is believed to satisfy Theorem 1.9 (independence across primes plus Bonferroni), but it is not proved and is not stated in this repository.
* **Problems 1 and 3** are not resolved.  §3 records the partial results proved here.
* **Prior work.**  A web search for later work on arXiv:2605.18644 and on these two questions found nothing that settles them.  This was a web search only, not a citation-index check.

## How to build

Lean 4 with Mathlib at the versions pinned in `lean-toolchain` and `lake-manifest.json`.  From the repository root:

    lake build LeanFormalizations.Combinatorics.CoveringSmooth235.AxiomCheckProblems
    lake build LeanFormalizations.Combinatorics.CoveringSmooth235.AxiomCheck

The first builds both results and prints the axioms of every Problem 2 and Problem 4 declaration named above; the second does the same for the Problem 1 and Problem 3 results of §3.  The modules they import are also part of the default `lake build`.  The Problem 2 certificate has 14 chunk files, which build in parallel in roughly 15–40 seconds each.
