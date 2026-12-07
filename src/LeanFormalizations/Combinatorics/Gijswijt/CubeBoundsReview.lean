/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.BoundedCubes

/-!
# Cube-bound quantifiers

A finite bound depending arbitrarily on the start is equivalent to CNC for `{2,3}`.
A universal linear bound adds a quantitative requirement.  The current seed data
give lower bounds on a possible constant, not upper bounds for arbitrary histories.

The finite result `not_boundedCubes_18440` is not `NoUniformCubeBound`.
Likewise, finitely many self-generating glue levels do not prove `LadderConjecture`.
Even that conjecture needs an additional small-seed theorem to refute every uniform
*far*-cube bound: square seeds alone put their cubes before twice the start length.

For a recursion proof, a possible framework is a coding by parent blocks with
boundary information, followed by recognizable S-adic substitutions.  This first
requires an actual morphism encoding of the overlaps, not merely the length
recurrence.  It also requires control of curling witnesses crossing boundaries.
References (frameworks, not CNC theorems):
* Berthé et al., https://arxiv.org/abs/1705.00167
* Durand, https://arxiv.org/abs/0807.3322

For Conjecture 22, an earlier 2-event only contradicts a *first* 2-event.
Local entry contradictions eliminate roots already covered by that reasoning;
the survivors still need a new argument producing an earlier event.  Neither
the support lemma nor the observed entry asymmetry supplies it presently.

Evidence limits: `rotten_reduced_roots.py` caps continuation at 400 steps by default and counts
capped survivors; there are none for any `q ≤ 27`.
`short_start_sat.py` still bounds the cube endpoint; its negative result is windowed.
-/

namespace LeanFormalizations.Gijswijt

/-- The existing far-cube bound with the start fixed. -/
def FarCubeBoundFor (S : List ℕ) (P : ℕ) : Prop :=
  ∀ n, 2 * S.length ≤ (ext S n).length →
    (∀ u ≤ n, curl (ext S u) ≠ 1) →
    ∀ y, EndsInCube (ext S n) y → y ≤ P

/-- Allowing an arbitrary finite bound for each start is exactly termination. -/
theorem exists_farCubeBoundFor_iff {S : List ℕ}
    (hS : ∀ x ∈ S, x = 2 ∨ x = 3) :
    (∃ P, FarCubeBoundFor S P) ↔ ¬ Immortal S := by
  classical
  constructor
  · rintro ⟨P, hP⟩ hI
    obtain ⟨n, hn, h3, hno⟩ := immortal_long_cubes hS hI P S.length
    have hne : ext S n ≠ [] := by
      intro he
      have := hI n
      rw [he] at this
      exact this rfl
    obtain ⟨y, hy⟩ := exists_endsInCube hne (by omega)
    have hbound := hP n (by rw [length_ext]; omega) (fun u _ => hI u) y hy
    exact hno y hbound hy
  · intro h
    have hdeath : ∃ t, curl (ext S t) = 1 := by
      simpa only [Immortal, not_forall, not_not] using h
    obtain ⟨t, ht⟩ := hdeath
    refine ⟨S.length + t, ?_⟩
    intro n _ halive y hy
    have hnt : n < t := by
      by_contra hnt
      exact halive t (by omega) ht
    have hlen := hy.2.1
    rw [length_ext] at hlen
    omega

/-- Open quantitative target.  A natural-number constant loses no generality
for the existence of a finite nonnegative real constant, by rounding upward. -/
def LinearFarCubeBound : Prop :=
  ∃ C : ℕ, ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) →
    FarCubeBoundFor S (C * S.length)

theorem cnc23_of_linearFarCubeBound (h : LinearFarCubeBound) :
    ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ Immortal S := by
  obtain ⟨C, hC⟩ := h
  intro S hS
  exact (exists_farCubeBoundFor_iff hS).1 ⟨C * S.length, hC S hS⟩

/-- A weaker quantitative target suffices: each far 3-event has SOME small cube
witness.  Other, redundant cube witnesses at that event may have large periods. -/
def LinearShortCubeWitness : Prop :=
  ∃ C : ℕ, ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) →
    ∀ n, 2 * S.length ≤ (ext S n).length →
      (∀ u ≤ n, curl (ext S u) ≠ 1) → curl (ext S n) = 3 →
      ∃ y ≤ C * S.length, EndsInCube (ext S n) y

theorem cnc23_of_linearShortCubeWitness (h : LinearShortCubeWitness) :
    ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ Immortal S := by
  obtain ⟨C, hC⟩ := h
  intro S hS hI
  obtain ⟨n, hn, h3, hno⟩ := immortal_long_cubes hS hI (C * S.length) S.length
  obtain ⟨y, hy, hc⟩ := hC S hS n (by rw [length_ext]; omega) (fun u _ => hI u) h3
  exact hno y hy hc

/-!
## Goodstein-style descent at scale changes

A candidate need not decrease at every appended letter.  It is enough that, from
each alive cube event, all sufficiently large future *minimal* cube witnesses
have smaller rank.  `immortal_long_cubes` supplies those events if the orbit lives
forever.  The threshold may depend on the entire current history.

This is a sufficient-condition interface, not a constructed potential.  A rank
defined using the unknown remaining lifetime would be circular as a proof method.
The proposed concrete search is a finite frontier of reproduction obligations:
consume a higher-level obligation and replace it by finitely many lower-level
ones.  Natural-number levels give a multiset order (ordinal below omega^omega);
hereditary levels would only be needed if this first representation fails.

Neither an obligation nor its level has yet been defined for curling words.
In particular, history is reusable: an earlier supporting cube does not by itself
consume anything.  A backwards dependency tree at one finite time is also not a
descent argument in forward time.  The known self-generating and repaired cubes
are required controls for any proposed consumption rule.
-/

/-- Open interface for a proposed rank.  `rank n` describes the state after `n`
appends.  Only alive cube events whose every witness is large must lower it. -/
def LargeCubeRankDescent {α : Type*} (S : List ℕ) (r : α → α → Prop)
    (rank : ℕ → α) : Prop :=
  ∀ n, (∀ u ≤ n, curl (ext S u) ≠ 1) → curl (ext S n) = 3 →
    ∃ P, ∀ m, n < m → (∀ u ≤ m, curl (ext S u) ≠ 1) →
      curl (ext S m) = 3 → (∀ y ≤ P, ¬ EndsInCube (ext S m) y) →
      r (rank m) (rank n)

/-- Descent only at sufficiently large cube scales already rules out immortality.
No monotonicity between those events is required. -/
theorem not_immortal_of_largeCubeRankDescent {α : Type*} {S : List ℕ}
    (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {r : α → α → Prop}
    (hwf : WellFounded r) (rank : ℕ → α) (hd : LargeCubeRankDescent S r rank) :
    ¬ Immortal S := by
  intro hI
  let events : Set α := {a | ∃ n, curl (ext S n) = 3 ∧ rank n = a}
  obtain ⟨n₀, _, hn₀, _⟩ := immortal_long_cubes hS hI 0 0
  have hne : events.Nonempty := ⟨rank n₀, n₀, hn₀, rfl⟩
  obtain ⟨a, ⟨n, hn, heq⟩, hmin⟩ := hwf.has_min events hne
  obtain ⟨P, hP⟩ := hd n (fun u _ => hI u) hn
  obtain ⟨m, hm, hm3, hlarge⟩ := immortal_long_cubes hS hI P (n + 1)
  have hdesc := hP m (by omega) (fun u _ => hI u) hm3 hlarge
  exact hmin (rank m) ⟨m, hm3, rfl⟩ (heq ▸ hdesc)

end LeanFormalizations.Gijswijt
