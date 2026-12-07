/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Support
import LeanFormalizations.Combinatorics.Gijswijt.Rotten

/-!
# Live roots: the bare second-separator word must not over-curl

`ShortStartSecondSeparatorFree` forbids `2 Y'3Y' 3` at `g ≥ 2q` after a start of length
`≤ 3q − 1`.  Every offset `j ≥ q − 1` of that word then sits at `g + j ≥ 3q − 1 ≥ |S|`, so it is a
generated letter, the curling number of everything before it.  History only raises curling
numbers (`curl_le_of_suffix`), so if the bare word from the opening `2` already over-curls at such
an offset, no start can write it.  Only *live* roots remain: 2, 5, 7, 14, 16, 40, 52, 85, 154 of the
5, 12, 20, 46, 86, 181, 350, 721, 1422 roots for `q = 4..12`.  Among the live roots, those whose
deficient `3`s of the second copy all sit in one block of `3`s (one crossing support needed) are
1, 0, 1, 2, 1, 1, 1, 1, 1 for `q = 4..12` (`223`, `22232`, `222322`, `222323`, `2223223`,
`22232223`, `222322232`, `2223222323`, `22232223223`): near-period-4 words.  The single-block
roots that are not live (`233` at `q = 4`; `2223`, `2233`, `3233` at `q = 5`) are why
`scripts/gijswijt/single_block.py threshold` finds them UNSAT for every history length tried: a generated
`2222`, `3332` or `3333` is impossible.  The live single-block roots are another matter: with
arbitrary history (SAT, `g ≤ n + 40` or `n + 60`), `223` at `q = 4` opens at start length 36
(`tight_second_separator_counterexample`'s shape), while `22232` at `q = 6` stays UNSAT for every
start length 20, 40, …, 200 (`scripts/gijswijt/single_block.py threshold 6 20 200 20 60`).

Liveness does not force long supports.  `after_two_root_short_witness` constrains a first-link
support of period `q < r < 2q` (`Y'` has period `r − q`, `Y'[r − q − 1] = 2`, `3(r − q) > q − 1`).
Live roots meeting those constraints with `r < 3q/2` exist at `q = 5`, 7 and every `q = 9..16`
(e.g. `3232` with `r = 7`; 15 roots at `q = 15`), so a seed bound of the form `|S| > 2r ≥ 3q`
cannot come from the witness constraints and liveness alone.
-/

namespace LeanFormalizations.Gijswijt

/-- The second-separator word `2 Y'3Y' 3` does not over-curl at any offset `j ≥ q − 1`
(`q = |Y'| + 1`): its bare prefix of length `j` has curling number at most the letter at `j`. -/
def LiveRoot (Y : List ℕ) : Prop :=
  ∀ j, Y.length ≤ j → j < 2 * Y.length + 3 →
    curl ((2 :: (Y ++ 3 :: Y ++ [3])).take j) ≤ (2 :: (Y ++ 3 :: Y ++ [3])).getD j 0

/-- `ShortStartSecondSeparatorFree` restricted to live roots. -/
def LiveShortStartSecondSeparatorFree : Prop :=
  ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ∀ Y : List ℕ, 3 ≤ Y.length →
    (∀ y ∈ Y, y = 2 ∨ y = 3) → curl (Y ++ 3 :: Y ++ 3 :: Y) ≤ 2 → LiveRoot Y →
    S.length ≤ 3 * (Y.length + 1) - 1 →
    ∀ n g, 2 * (Y.length + 1) ≤ g → (∀ u ≤ n, curl (ext S u) ≠ 1) →
    g + 2 * Y.length + 3 ≤ (ext S n).length →
    ((ext S n).drop g).take (2 * Y.length + 3) ≠ 2 :: (Y ++ 3 :: Y ++ [3])

/-- A root that over-curls at a generated offset is never written after a short start, whatever
the orbit does: only live roots matter. -/
theorem shortStartSecondSeparatorFree_of_live (h : LiveShortStartSecondSeparatorFree) :
    ShortStartSecondSeparatorFree := by
  intro S hS Y hY3 hY hcurl hSlen n g hg halive hlen hEq
  by_cases hlive : LiveRoot Y
  · exact h S hS Y hY3 hY hcurl hlive hSlen n g hg halive hlen hEq
  · simp only [LiveRoot, not_forall, not_le] at hlive
    obtain ⟨j, hj1, hj2, hlt⟩ := hlive
    set P := 2 :: (Y ++ 3 :: Y ++ [3]) with hP
    set W := ext S n with hW
    have hpos : W.length > g + j := by omega
    have hgen := ext_getD_generated S (s := n) (j := g + j) (by omega) hpos
    rw [← hW] at hgen
    have hget : W.getD (g + j) 0 = P.getD j 0 := by
      rw [← hEq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj2, List.getElem?_drop]
    have htake : (W.drop g).take j = P.take j := by
      rw [← hEq, List.take_take, min_eq_left (by omega)]
    have hsuf : P.take j <:+ W.take (g + j) := by
      rw [List.take_add, htake]
      exact List.suffix_append _ _
    have hne : P.take j ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp [hP] at this
      omega
    have := curl_le_of_suffix hsuf hne
    omega

end LeanFormalizations.Gijswijt
