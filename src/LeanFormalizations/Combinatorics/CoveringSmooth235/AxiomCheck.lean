/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Statement

/-!
# Axiom gate for the covering-smooth235 lane

Not imported by the root module.  Build it on demand:

    lake build LeanFormalizations.Combinatorics.CoveringSmooth235.AxiomCheck

A headline is proved exactly when its line lists only `propext`, `Classical.choice`,
`Quot.sound`.  `sorryAx` means open; `Lean.ofReduceBool` / `Lean.trustCompiler` means a
`native_decide` slipped in, which this lane forbids.
-/

open LeanFormalizations.CoveringSmooth235

-- controls
#print axioms davenport_isSmoothCovering
#print axioms hklt_thm_1_11
#print axioms hklt_thm_1_12
-- least modulus 9: the lcm
#print axioms K9_twentyfive_dvd_lcm
#print axioms K9_twentyseven_dvd_lcm
#print axioms K9_thirtytwo_dvd_lcm
#print axioms K9_sixtyfour_dvd_lcm
#print axioms K9_eightyone_dvd_lcm
#print axioms K9_129600_dvd_lcm
#print axioms K9_lcm_ge
-- least modulus 9: structure
#print axioms K9_forced_moduli
#print axioms K9_no_one_parity_design
-- bonus: least modulus 8 (HKLT Problem 3)
#print axioms K8_not_dvd_2e8_3e2_5e2
#print axioms K8_not_dvd_2e8_3e3_5e1
