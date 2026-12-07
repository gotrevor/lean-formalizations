/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Support

/-!
# The truncated-run obstruction to a seam-event descent

In the reduced Conjecture 22 configuration the early word is `E = Y'3Y'3Y'`.
The periodic root `Y'3` is NOT self-generating: the missing last letter of its
third copy would be `3`, whereas `curl E = 2`.  Thus `NecklaceRunEntry` does not
apply to this root.  Nor does non-self-generation alone supply a deficient 3
inside this run, whose length is only `3q - 1`, rather than a full cube.

The mirrored family distinguishes the letters: the root `2232` is self-generating
and has a 2-event at length 11.  Its orbit has a later 3-power at length 41, as
checked below and by `scripts/gijswijt/rotten_reduced_roots.py 3 6 control`.
-/

namespace LeanFormalizations.Gijswijt

/-- A nonempty self-generating root forces its own last letter at the final
position of the third copy. -/
theorem selfGen_curl_almost_cube {R : List ℕ} (hne : R ≠ []) (h : SelfGen R) :
    curl ((cube R).take (3 * R.length - 1)) = R.getD (R.length - 1) 0 := by
  have hpos := List.length_pos_of_ne_nil hne
  have ht : (cube R).take (3 * R.length - 1) = R ++ R ++ R.take (R.length - 1) := by
    simp only [cube, List.take_append]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [List.length_append,
      show 3 * R.length - 1 - (R.length + R.length) = R.length - 1 by omega]
  rw [ht]
  exact h _ (by omega)

/-- The period root of an exponent-3 seam event can only be self-generating
when the prefixed letter is 2.  In particular, a 3-event's root is excluded. -/
theorem seamEvent_three_selfGen_letter {S : List ℕ} {a s q : ℕ}
    (hw : SeamEventWith S a s q 3)
    (hself : SelfGen ((ext S s).take q)) : a = 2 := by
  obtain ⟨_, hper, hlast⟩ := seamEvent_unpack hw
  have hq := hw.1
  have hlen := hw.2.1
  have hcurl := curl_add_one_of_seamEventWith hw
  let E := ext S s
  let R := E.take q
  have hlenE : E.length + 1 = 3 * q := hlen
  have hRlen : R.length = q := by simp [R, E]; omega
  have hne : R ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [hRlen, List.length_nil] at this
    omega
  have htake : (cube R).take (3 * R.length - 1) = E := by
    apply List.ext_getElem?
    intro k
    by_cases hk : k < E.length
    · rw [List.getElem?_take_of_lt (by omega)]
      exact getElem?_cube_of_hasPeriod hq hper (by omega) hk (by omega)
    · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have heq := selfGen_curl_almost_cube hne hself
  rw [htake, hRlen] at heq
  have hget : R.getD (q - 1) 0 = a := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), hlast]
    rfl
  rw [hget] at heq
  change curl E + 1 = 3 at hcurl
  omega

theorem three_seam_root_not_selfGen {S : List ℕ} {s q : ℕ}
    (hw : SeamEventWith S 3 s q 3) : ¬ SelfGen ((ext S s).take q) := by
  intro hself
  have := seamEvent_three_selfGen_letter hw hself
  omega

/-- A surviving local-entry root need not have any 3 in the observed third copy.
The missing final 3 cannot serve as an input to `deficient_three_witness`. -/
theorem truncated_run_no_deficient_three_control :
    curl [2,3,2,3,2] = 2 ∧
    ¬ SelfGen [2,3] ∧
    entryContraFrom [2,3] 1 = false ∧
    (∀ j ∈ List.range' 4 1, ([2,3,2,3,2] : List ℕ).getD j 0 = 2) := by
  native_decide

/-- Mirrored-family control: the early 2-event's root IS self-generating.
The later square prefixed by 3 does not beat the curling number, so is not a seam event. -/
theorem mirrored_two_event_control :
    SelfGen [2,2,3,2] ∧
    SeamEventWith [2,2,3,2,2,2,3,2,2,2,3] 2 0 4 3 ∧
    (let V := ext [2,2,3,2,2,2,3,2,2,2,3] 30
     V.length = 41 ∧ curl V = 3 ∧
     3 :: V = (List.replicate 2 ((3 :: V).take 21)).flatten) := by
  unfold SeamEventWith
  native_decide

/-! ## A return obstruction, without reconstructing an earlier seam event

New proposed target: once an alive 3-event prefix E has formed, no later word in
that orbit contains 2E.  This is stronger than forbidding a later exact 2-power,
but removes the need to align an internal supporting cube with the origin.

Probe: `scripts/gijswijt/rotten_reduced_roots.py 1 18 return stats`, and the same range
with `after=3`.  Across 184120 valid event roots there are no returns after either
letter and no cap survivors.  This is
not just immediate death: at q=18, 3062 roots generate at least 36 further
letters, and the maximum is 118.  These are numerical observations, not proofs
of either universal Prop below.  No proof mechanism is presently established.
-/

/-- Proposed sufficient obstruction for Conjecture 22. -/
def ThreeEventNoTwoReturn : Prop :=
  ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ∀ s q t,
    SeamEventWith S 3 s q 3 → s ≤ t →
    (∀ u ≤ t, curl (ext S u) ≠ 1) →
    ¬ (2 :: ext S s).IsInfix (ext S t)

/-- Stronger proposed obstruction: the event word itself never recurs at a
positive offset while the orbit is alive.  The probe found no recurrence after
either 2 or 3 through q=18. -/
def ThreeEventNoReturn : Prop :=
  ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ∀ s q t m,
    SeamEventWith S 3 s q 3 → s ≤ t →
    (∀ u ≤ t, curl (ext S u) ≠ 1) → 0 < m →
    ((ext S t).drop m).take (ext S s).length ≠ ext S s

/-- Numerical finite-range result (not kernel-certified): exhaustive
event-root enumeration through q=18, both possible preceding letters, zero survivors
at the 400-step cap.  `ext_ext` transfers an orbit that has reached E to the orbit
starting at E, so the root enumeration covers arbitrary original starts S.
Evidence: the two return-mode runs documented above; independent Lean positive
controls below and the persistent Python CLI suite. -/
theorem threeEvent_noReturn_le_eighteen {S : List ℕ}
    (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s q t m : ℕ}
    (hw : SeamEventWith S 3 s q 3) (hq : q ≤ 18) (hst : s ≤ t)
    (halive : ∀ u ≤ t, curl (ext S u) ≠ 1) (hm : 0 < m) :
    ((ext S t).drop m).take (ext S s).length ≠ ext S s := by
  sorry

/-- A reduced later 2-event contains the whole early event word after a 2.
This is the exact bridge consumed by the no-return proposal. -/
theorem reduced_two_prefix_isInfix {S : List ℕ} {s q t p : ℕ}
    (hw₃ : SeamEventWith S 3 s q 3) (hw₂ : SeamEventWith S 2 t p 3)
    (hst : s ≤ t) (hpq : 2 * q < p) :
    (2 :: ext S s).IsInfix (ext S t) := by
  have hp := hw₂.1
  have hElen := hw₃.2.1
  have hVlen := hw₂.2.1
  obtain ⟨_, hper, htwo⟩ := seamEvent_unpack hw₂
  obtain ⟨T, hT⟩ := ext_prefix S hst
  have hwindow : ((ext S t).drop (p - 1)).take ((ext S s).length + 1) =
      2 :: ext S s := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < (ext S s).length + 1
    · rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
      cases i with
      | zero => simpa using htwo
      | succ j =>
        simp only [List.getElem?_cons_succ]
        rw [show p - 1 + (j + 1) = j + p by omega,
          ← (List.hasPeriod_iff_getElem?.1 hper) j (by omega),
          ← hT, List.getElem?_append_left (by omega)]
    · rw [List.getElem?_take_eq_none (by omega),
        List.getElem?_eq_none (by simp; omega)]
  rw [← hwindow]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- The return obstruction implies CLSW Conjecture 22.  The obstruction itself
is open; this theorem does not assume the existing sorried no-reduced theorem. -/
theorem conjecture22_of_noTwoReturn (h : ThreeEventNoTwoReturn) : CLSWConjecture22 := by
  apply conjecture22_of_not_aliveDoublyActive
  intro S hS hactive
  obtain ⟨s, q, t, p, hst, _, hw₃, _, h₂, hw₂, hpq⟩ :=
    aliveDoublyActive_reduced hS hactive
  exact h S hS s q t hw₃ hst.le h₂.2
    (reduced_two_prefix_isInfix hw₃ hw₂ hst.le hpq)

/-- The mirrored event really returns, before death, at offset 21 after a 3.
Any letter-independent version of the proposed obstruction must fail here. -/
theorem mirrored_event_returns :
    let E : List ℕ := [2,2,3,2,2,2,3,2,2,2,3]
    (ext E 21).getD 20 0 = 3 ∧
    ((ext E 21).drop 21).take E.length = E ∧
    (∀ u ≤ 21, curl (ext E u) ≠ 1) := by
  native_decide

/-- A second mirrored control: the 2-event word for Y'=232 reproduces an entire
copy of itself immediately, hence returns after 2 at offset 11. -/
theorem mirrored_event_returns_after_two :
    let E : List ℕ := [2,3,2,2,2,3,2,2,2,3,2]
    SeamEventWith E 2 0 4 3 ∧ ext E 11 = E ++ E ∧
    E.getLast? = some 2 ∧ (∀ u ≤ 11, curl (ext E u) ≠ 1) := by
  unfold SeamEventWith
  native_decide

/-! ### Defect direction and the cost of repairing it

An over-curl in a word at a generated position cannot be repaired by history.
An under-curl can.  Counting the two together loses the seed obstruction.
The two q=5 fixtures below exhibit exact overlapping support chains 13 → 42
and 13 → 40.  The first cube has no over-curl, but its repairing cube does,
at absolute position 110, so these configurations require at least 111 seed
letters.  This is a statement about these words, not all q=5 configurations.

The diagnostic also corrects the reported SAT exclusions through n=139:
the supplied 140-letter seeds can be shortened to 135 and 136, respectively,
with the same target at position 140.  Those are exact prefix-seed minima for
these words, not unrestricted minima.  Python diagnostic and independent
replay controls: `scripts/gijswijt/cube_seed.py test`.
-/

/-- A bare over-curl forces its absolute position inside the seed, regardless
of the history preceding this occurrence. -/
theorem overcurl_forces_seed {S W : List ℕ} {n t i : ℕ}
    (hi0 : 0 < i) (hi : i < W.length)
    (hover : W.getD i 0 < curl (W.take i))
    (hlen : t + W.length ≤ (ext S n).length)
    (hW : ((ext S n).drop t).take W.length = W) : t + i < S.length := by
  by_contra h
  have hstart : S.length ≤ t + i := by omega
  have hVlen : t + i < (ext S n).length := by omega
  have hWi : W.getD i 0 = (ext S n).getD (t + i) 0 := by
    rw [← hW]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hgen := ext_getD_generated S (s := n) (j := t + i) hstart hVlen
  have htake : W.take i = ((ext S n).drop t).take i := by
    rw [← hW, List.take_take, min_eq_left hi.le]
  have hsuf : W.take i <:+ (ext S n).take (t + i) := by
    rw [htake, List.take_add]
    exact List.suffix_append _ _
  have hne : W.take i ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [List.length_take, List.length_nil] at this
    omega
  have hle := curl_le_of_suffix hsuf hne
  rw [hWi, hgen] at hover
  omega

/-- Saved q=5 word with Y'=2322.  Digits encode letters, not an integer. -/
def repairWord2322 : List ℕ :=
  "3332223222322322323332322332322232232322232223223232223222322322322332322232232322232223223232223222322322322332322232232322232223223232223222322323223".toList.map
    (fun c => c.toNat - '0'.toNat)

/-- Saved q=5 word with Y'=2232. -/
def repairWord2232 : List ℕ :=
  "2333232232222322232322223223223223222323223222322232322322232223232222322322232322322232223232232223222323222232232223232232223222323223222322232322323".toList.map
    (fun c => c.toNat - '0'.toNat)

/-- Both saved examples regenerate from shorter prefixes than previously reported.
The immediately preceding position fails, establishing minimality for each word. -/
theorem repair_words_shorter_seeds :
    ext (repairWord2322.take 135) 16 = repairWord2322 ∧
    ext (repairWord2232.take 136) 15 = repairWord2232 ∧
    curl (repairWord2322.take 134) ≠ repairWord2322.getD 134 0 ∧
    curl (repairWord2232.take 135) ≠ repairWord2232.getD 135 0 ∧
    (∀ u ≤ 16, curl (ext (repairWord2322.take 135) u) ≠ 1) ∧
    (∀ u ≤ 15, curl (ext (repairWord2232.take 136) u) ≠ 1) := by
  native_decide

/-- The shorter seeds still generate the root-conditioned target at position 140. -/
theorem repair_words_second_separator :
    repairWord2322.drop 140 = [2,2,3,2,2,3,2,3,2,2,3] ∧
    repairWord2232.drop 140 = [2,2,2,3,2,3,2,2,3,2,3] ∧
    curl ([2,3,2,2] ++ 3 :: [2,3,2,2] ++ 3 :: [2,3,2,2]) = 2 ∧
    curl ([2,2,3,2] ++ 3 :: [2,2,3,2] ++ 3 :: [2,2,3,2]) = 2 := by
  native_decide

/-- The inner cubes have no over-curl anywhere.  Their deficient 3s are repaired
by actual cubes of periods 42 and 40, ending before the inner cubes end. -/
theorem repair_words_support_chain :
    let A := (repairWord2322.drop 111).take 13
    let B := (repairWord2232.drop 111).take 13
    cube A = (repairWord2322.drop 111).take 39 ∧
    cube B = (repairWord2232.drop 111).take 39 ∧
    (∀ i < 39, curl ((cube A).take i) ≤ (cube A).getD i 0) ∧
    (∀ i < 39, curl ((cube B).take i) ≤ (cube B).getD i 0) ∧
    curl ((cube A).take 36) = 2 ∧ curl (repairWord2322.take 147) = 3 ∧
    curl ((cube B).take 37) = 2 ∧ curl (repairWord2232.take 148) = 3 ∧
    cube ((repairWord2322.drop 21).take 42) = (repairWord2322.drop 21).take 126 ∧
    cube ((repairWord2232.drop 28).take 40) = (repairWord2232.drop 28).take 120 := by
  native_decide

/-- Each repairing cube already over-curls at absolute index 110. -/
theorem repair_words_outer_overcurl :
    curl (((repairWord2322.drop 21).take 126).take 89) = 4 ∧
    ((repairWord2322.drop 21).take 126).getD 89 0 = 3 ∧
    curl (((repairWord2232.drop 28).take 120).take 82) = 4 ∧
    ((repairWord2232.drop 28).take 120).getD 82 0 = 3 := by
  native_decide

/-- Quantitative cost for the first exact repair configuration. -/
theorem repair2322_seed_lower_bound {S : List ℕ} {n : ℕ}
    (hlen : 147 ≤ (ext S n).length)
    (hcopy : ((ext S n).drop 21).take 126 = (repairWord2322.drop 21).take 126) :
    111 ≤ S.length := by
  have hlenW : ((repairWord2322.drop 21).take 126).length = 126 := by native_decide
  have hover : ((repairWord2322.drop 21).take 126).getD 89 0 <
      curl (((repairWord2322.drop 21).take 126).take 89) := by native_decide
  have := overcurl_forces_seed (S := S) (n := n) (t := 21) (i := 89)
    (by omega) (by rw [hlenW]; omega) hover (by rw [hlenW]; omega)
    (by simpa only [hlenW] using hcopy)
  omega

/-- The second exact repair configuration has the same seed lower bound. -/
theorem repair2232_seed_lower_bound {S : List ℕ} {n : ℕ}
    (hlen : 148 ≤ (ext S n).length)
    (hcopy : ((ext S n).drop 28).take 120 = (repairWord2232.drop 28).take 120) :
    111 ≤ S.length := by
  have hlenW : ((repairWord2232.drop 28).take 120).length = 120 := by native_decide
  have hover : ((repairWord2232.drop 28).take 120).getD 82 0 <
      curl (((repairWord2232.drop 28).take 120).take 82) := by native_decide
  have := overcurl_forces_seed (S := S) (n := n) (t := 28) (i := 82)
    (by omega) (by rw [hlenW]; omega) hover (by rw [hlenW]; omega)
    (by simpa only [hlenW] using hcopy)
  omega

/-- The q=4 supporting run defeats "every support chain must reach an over-curl":
its two third-copy defects are under-curls at the origin, and its cube needs
36 seed letters.  At the origin there is no earlier history to repair them. -/
theorem support17_undercurl_control :
    let R := "33222322232223322".toList.map (fun c => c.toNat - '0'.toNat)
    R.length = 17 ∧ cubeSeed R = 36 ∧
    (∀ i < 51, curl ((cube R).take i) ≤ (cube R).getD i 0) ∧
    curl ((cube R).take 34) = 2 ∧ (cube R).getD 34 0 = 3 ∧
    curl ((cube R).take 35) = 2 ∧ (cube R).getD 35 0 = 3 := by
  native_decide

/-- A necklace control generates a whole cube from less than one period.
There is no universal two-period seed lower bound to use in the repair argument. -/
theorem necklace21_short_seed_control :
    let R := "222322232232223222323".toList.map (fun c => c.toNat - '0'.toNat)
    R.length = 21 ∧ cubeSeed R = 11 := by
  native_decide

/-- Two full copies need not have curling number exactly two: the primitive
self-generating root 3222 opens with 3, and its square ends in the shorter cube
222.  Even generation of the entire third copy does not force an entry defect.
This does not assert that such a terminal support is reachable from the
forbidden-pattern configuration; excluding that is a separate obligation. -/
theorem square_entry_three_control :
    let R : List ℕ := [3,2,2,2]
    R.getD 0 0 = 3 ∧ curl (R ++ R) = 3 ∧ SelfGen R := by
  unfold SelfGen
  native_decide

/-- A root opening with 3 does not by itself force a third-copy entry defect. -/
theorem not_square_entry_deficiency :
    ¬ (∀ R : List ℕ, R ≠ [] → R.getD 0 0 = 3 → curl (R ++ R) = 2) := by
  intro h
  have heq := h [3,2,2,2] (by decide) (by decide)
  have hthree := square_entry_three_control.2.1
  change curl ([3,2,2,2] ++ [3,2,2,2]) = 3 at hthree
  omega

end LeanFormalizations.Gijswijt
