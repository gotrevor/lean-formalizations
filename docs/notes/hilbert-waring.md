# Hilbert–Waring: the existence form, stated

*Written by Claude at Trevor Morris's direction.*

**Status: work in progress.  The headline `hilbert_waring` is a disclosed `sorry`.**  Nothing here claims a proof yet.

## The statement

Waring (1770) asked whether, for each exponent `k`, a fixed number of `k`-th powers suffices to write every natural number.  Hilbert (1909) proved that it does.

```lean
theorem hilbert_waring (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : ℕ, ∀ n : ℕ, ∃ f : Fin s → ℕ, n = ∑ i, f i ^ k
```

`LeanFormalizations.HilbertWaring.hilbert_waring`, in `src/LeanFormalizations/NumberTheory/HilbertWaring/Statement.lean`.  Only the existence of a bound is claimed, not the least value `g(k) = 2ᵏ + ⌊(3/2)ᵏ⌋ − 2` and not the asymptotic `G(k)`.

## What to audit

The statement is the whole trusted surface: a bare equation under three quantifiers, with no side predicate.

* "A sum of at most `s` powers" is modelled as "a sum of exactly `s` summands", `f : Fin s → ℕ`.  The two agree because `0 = 0ᵏ` is an allowed summand, so unused slots are padded with zero.
* The one way to state this wrongly is to **add** a hypothesis.  A positivity condition `∀ i, 0 < f i` would make the theorem false (`1` is not a sum of exactly four positive squares).  Check that there is none.

Two kernel-checked anchors (`decide`) show that the statement computes as intended: `7` as four squares and `23` as nine cubes, the classic numbers that force `g(2) = 4` and `g(3) = 9`.

## Intended proof route

The elementary Schnirelmann–Linnik route, which avoids the Hardy–Littlewood circle method (Nathanson, *Additive Number Theory: The Classical Bases*, Ch. 3):

1. **Hilbert's identity.**  `(x₁² + ⋯ + x₅²)ᵏ` is a positive rational combination of `2k`-th powers of integer linear forms.
2. With Lagrange's four-square theorem (`Nat.sum_four_squares` in Mathlib), the `k`-th powers have positive Schnirelmann density.
3. **Schnirelmann's theorem.**  A set containing `0` with positive Schnirelmann density is an additive basis of finite order.

Mathlib already has Schnirelmann density, the one-step covering lemma (`σ(A) + σ(B) ≥ 1 ⇒ A + B = ℕ`) and Lagrange's theorem.  The two genuine builds are Schnirelmann's theorem (the density-increment iteration) and Hilbert's identity.

## Disclosed `sorry`

| Declaration | Status |
|---|---|
| `hilbert_waring` | `sorry`: the headline, not yet proved |

`#print axioms LeanFormalizations.HilbertWaring.hilbert_waring`, verified 2026-12-07 (Lean 4.36.0, Mathlib v4.36.0): `propext`, `sorryAx`, `Classical.choice`, `Quot.sound`.
