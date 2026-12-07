/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Siblings
import LeanFormalizations.Combinatorics.Gijswijt.Potential
import LeanFormalizations.Combinatorics.Gijswijt.Chains
import LeanFormalizations.Combinatorics.Gijswijt.Funnel
import LeanFormalizations.Combinatorics.Gijswijt.BoundedCubes
import LeanFormalizations.Combinatorics.Gijswijt.Support
import LeanFormalizations.Combinatorics.Gijswijt.SeamDescent

/-!
# Maze: closed routes toward the Curling Number Conjecture

One row per walked hall.  `refuted`: a sibling satisfies everything the route uses, so it cannot
prove CNC.  `wall`: the route is not false but has no mechanism; its reopen Prop names what is
missing.  Each row cites the declarations its verdict rests on (the `#guard`s at the end check this).
-/

namespace LeanFormalizations.Gijswijt.Maze

/-- A row's Lean record: the declarations its verdict rests on, and (for a `wall` row) the
`def … : Prop` nodes whose truth would reopen it.  The names are ``` ``Foo.bar ``` literals, so the
elaborator rejects a missing declaration and a rename breaks the build. -/
structure Link where
  row : String
  decls : List Lean.Name
  reopen : List Lean.Name := []

inductive Verdict | refuted | wall
  deriving DecidableEq, Repr

structure Row where
  name : String
  verdict : Verdict
  /-- Why, in a sentence; the declarations in `mazeLinks` carry the content. -/
  why : String

def register : List Row := [
  ⟨"square-ending + power bound relaxation", .refuted,
    "The Fibonacci word has every long prefix ending in a square and no fourth power, which is " ++
    "all an immortal {2,3} orbit gives apart from letter = exponent (2026-10-06)."⟩,
  ⟨"classify relaxed survivors, then impose exactness", .wall,
    "Relaxed survivors grow about ×1.21 per letter; there is no small family to check " ++
    "exactness against.  Reopen if immortal orbits themselves must have low complexity."⟩,
  ⟨"use the numeric values of letters", .refuted,
    "curl is invariant under injective relabelling, so every injective exponent code is " ++
    "conjugate to CNC; e.g. swapping 2 and 3 gives identical Ω(n).  Only non-injective codes " ++
    "are genuine siblings, and those live far longer (code 001: 2007 steps vs 118)."⟩,
  ⟨"finite-memory survival", .refuted,
    "An orbit decided by bounded-period witnesses from some point on is finite-state, hence " ++
    "eventually periodic, hence mortal (Lemma A).  This route is closed in CNC's favour: " ++
    "immortality needs unbounded witness periods infinitely often."⟩,
  ⟨"transfer Currie–Rampersad (squares beginning everywhere) by reversal", .refuted,
    "Reversed prefixes of their 7/3-free word would give cube-free square-ending words only if " ++
    "minimal squares were bounded, and they prove no 7/3-free binary word is squareful."⟩,
  ⟨"tight squares predict death", .refuted,
    "Mignosi–Restivo–Salemi forces infinitely many tight steps (exponent < φ²), but tight " ++
    "steps survive 20+ more steps as often as loose ones (30% vs 25%, length-16 starts)."⟩,
  ⟨"block renormalization (2^a 3 blocks as a derived machine)", .refuted,
    "Block-curl 2 does not determine the next block even with witness data; letter squares " ++
    "straddle block boundaries."⟩,
  ⟨"local fuel potential (Goodstein-style, on the live squares)", .refuted,
    "Naive budgets fail: at largest live square period 1 an orbit still has 116 steps, so no " ++
    "budget f with f(1) < 116 bounds remaining life; longest repeated suffix fails the same " ++
    "way (59 steps at length 2).  A finite witness cannot refute an arbitrary f (f(1) ≥ 116 " ++
    "stands), so this closes only those size budgets, not local potentials in general."⟩,
  ⟨"Case B ladders die because glue cannot mimic pre-anchor context", .refuted,
    "The lossy sibling's ladder 1 → 5 → 36 → 268 has equal junction left extensions in both " ++
    "copies at every level; the constraint is satisfiable."⟩,
  ⟨"immortal orbits must avoid the short funnel triggers", .refuted,
    "Funnel triggers (8–14 letters) regenerate their funnel in isolation, but in context they " ++
    "are mostly not lethal (F02: 10 of 2789; F04: 0 of 2796), because history adds witnesses."⟩,
  ⟨"local (bounded-window) proof of the necklace conjecture", .refuted,
    "Near-necklaces exist: a period-40 word self-generates at every position but one, and for " ++
    "p = 40, 50 the minimised UNSAT core is all p positions (2026-10-09)."⟩,
  ⟨"Conjecture 22 via the cube-seed / necklace classification", .refuted,
    "Self-generating necklaces exist at periods 90 and 114; a period-114 one builds its cube " ++
    "from a 116-letter seed, so the premise of conjecture22_of_cubeSeed is false."⟩,
  ⟨"CNC for {2,3} starts via far-out cube periods bounded by 21", .refuted,
    "The 116-letter seed of a period-114 necklace reaches a period-114 cube at length 342, " ++
    "past twice the start; random starts had no power against cube-shaped starts."⟩,
  ⟨"CNC for {2,3} starts via a uniform far-out cube bound P ≤ 18440", .refuted,
    "One glue lineage has seeds under 1.5 periods at every level through 18441, so " ++
    "BoundedCubes 18440 fails (orbit numerics as sorry).  Larger bounds stay open: refuting " ++
    "them needs small seeds at every level (NoUniformCubeBound, believed)."⟩,
  ⟨"Conjecture 22 via forbidding 2Y'3Y'3 locally (arbitrary history)", .refuted,
    "At q = 4 alive {2,3} orbits write 2Y'3Y'3 with Y' a 3-event root: a 26-letter start " ++
    "running through 2Y' (Y' = 322, only 3Y'3 generated), and a 44-letter start after which " ++
    "every letter is generated (Y' = 223, g = 44).  The route stays open with a short start, " ++
    "|S| ≤ 3q − 1 (ShortStartSecondSeparatorFree, believed, exhaustive for q ≤ 13)."⟩,
  ⟨"Conjecture 22 via a generic no-self-return for short starts (ignoring the event word)", .refuted,
    "The 11-letter start 22322232232 (length 3q − 1 for q = 4, final curl 2) has an alive " ++
    "2-event of period 21 > 2q, and random short starts return at lengths 11 to 20.  A proof " ++
    "must use the event word E = Y'3Y'3Y'; the per-root form stays open " ++
    "(ThreeEventNoTwoReturn, believed; root_orbit.py finds no return for q ≤ 26)."⟩,
  ⟨"Conjecture 22 via a defect at the entry of the outermost repair cube's third copy", .refuted,
    "Follow the repair chain to a cube with no repair and force its third-copy entry into the " ++
    "seed.  A self-generating cube escapes even when it opens with 3 (R = 3222: RR ends in 222), " ++
    "the q = 5 terminal repair cubes open with 2, and first-link periods r < 3q/2 exist for live " ++
    "roots.  REOPEN IF an invariant is preserved when passing to a repairing cube, follows from " ++
    "the 3-event, and either excludes self-generating terminal roots or forces a defect beyond " ++
    "index 3q − 2 (test it on the q = 4, 5 long-history examples first)."⟩
]

def mazeLinks : List Link := [
  ⟨"square-ending + power bound relaxation",
    [``relaxation_sibling, ``Literature.fibonacci_prefix_repetitions,
      ``Literature.fibonacci_fourth_power_free], []⟩,
  ⟨"classify relaxed survivors, then impose exactness",
    [``relaxedCount_exponential], [``ImmortalLowComplexity]⟩,
  ⟨"use the numeric values of letters",
    [``curl_map_of_injective, ``extCode_map, ``lossy001_long_tail], []⟩,
  ⟨"finite-memory survival",
    [``immortal_long_witnesses, ``immortal_not_eventuallyPeriodic], []⟩,
  ⟨"transfer Currie–Rampersad (squares beginning everywhere) by reversal",
    [``Literature.CurrieRampersad_not_squareful, ``cubeFree_squareEnding_finite], []⟩,
  ⟨"tight squares predict death", [``tight_step_survives, ``immortal_tight_squares], []⟩,
  ⟨"block renormalization (2^a 3 blocks as a derived machine)", [``block_renorm_not_closed], []⟩,
  ⟨"local fuel potential (Goodstein-style, on the live squares)", [``fuel_not_largest_square], []⟩,
  ⟨"Case B ladders die because glue cannot mimic pre-anchor context",
    [``lossy_junction_leftExt_agree, ``powerStart_rootDepth_le_three], []⟩,
  ⟨"immortal orbits must avoid the short funnel triggers", [``trigger_not_lethal], []⟩,
  ⟨"local (bounded-window) proof of the necklace conjecture", [``nearNecklace40_one_defect], []⟩,
  ⟨"Conjecture 22 via the cube-seed / necklace classification",
    [``not_cubeSeedConjecture, ``cubeSeed_counter114], []⟩,
  ⟨"CNC for {2,3} starts via far-out cube periods bounded by 21",
    [``not_boundedCubes_21, ``ext_counter114], []⟩,
  ⟨"CNC for {2,3} starts via a uniform far-out cube bound P ≤ 18440",
    [``not_boundedCubes_18440, ``not_boundedCubes_of_seed, ``ext_ladder18441], [``NoUniformCubeBound]⟩,
  ⟨"Conjecture 22 via forbidding 2Y'3Y'3 locally (arbitrary history)",
    [``late_second_separator_counterexample, ``tight_second_separator_counterexample],
    [``ShortStartSecondSeparatorFree]⟩,
  ⟨"Conjecture 22 via a generic no-self-return for short starts (ignoring the event word)",
    [``generic_start_self_return], [``ThreeEventNoTwoReturn]⟩,
  ⟨"Conjecture 22 via a defect at the entry of the outermost repair cube's third copy",
    [``not_square_entry_deficiency, ``square_entry_three_control], [``ShortStartSecondSeparatorFree]⟩
]

-- Every row cites at least one declaration, every `wall` row names a reopen `Prop`, and every
-- link belongs to a row.
#guard register.all fun h =>
  mazeLinks.any (fun l => l.row == h.name && !l.decls.isEmpty) &&
    (h.verdict != .wall || mazeLinks.any (fun l => l.row == h.name && !l.reopen.isEmpty))
#guard mazeLinks.all fun l => register.any (·.name == l.row)

end LeanFormalizations.Gijswijt.Maze
