/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2Potential
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2Control
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem4

/-!
# Axiom report for HKLT Problems 2 and 4

Not imported by the root module (it only prints).  Build on demand:

    lake build LeanFormalizations.Combinatorics.CoveringSmooth235.AxiomCheckProblems

Expected: only `propext`, `Classical.choice`, `Quot.sound` on every line.
-/

open LeanFormalizations.CoveringSmooth235

#print axioms hklt_problem2_le_five
#print axioms spec_K6_ok

-- Problem 2 for every `a`: the conditioned weighted union bound (`weighted_union_bound`), proved
-- through the level-state game (soundness, bridge, kernel certificate DAG).
#print axioms weighted_union_bound
#print axioms P2Game.sem_leaf
#print axioms P2Game.sem_of_entryOK
#print axioms P2Game.hklt_problem2_of_root
#print axioms P2Game.sem_root
#print axioms hklt_problem2

-- Known-answer control: HKLT Thm 1.8(viii)'s covering at `2^6 3^3 5`, so the `3^2` cap is sharp.
#print axioms hklt_thm_1_8_viii
#print axioms problem2_three_cap_sharp

-- Problem 4, first question: Theorem 1.9 fails without `L = 2^a 3^b 5^c` (two-group counterexample).
#print axioms Problem4.hkltBound_two_groups
#print axioms Problem4.hklt_problem4_negative
#print axioms Problem4.not_thm19General
-- Problem 4, second question (partial): Theorem 1.9 fails for lcms with 68 prime factors.
#print axioms Problem4.not_thm19UpToPrimes_68
