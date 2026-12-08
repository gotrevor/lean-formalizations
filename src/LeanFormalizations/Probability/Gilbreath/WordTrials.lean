/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.AtomTrials

/-!
# Fixed support-word trials

The constant-run tests in `AtomTrials.lean` use only a small part of the i.i.d. input law.
In fact every fixed finite word whose letters are positive-mass atoms recurs on any infinite
sequence of predictable opportunities. Consequently, on a path with only finitely many
diagonal escapes, appending any such word to a sufficiently late prefix must be safe.

Unlike a failure-localized open reciprocal premise, this is a proved law-dependent constraint.
The eventual cutoff may depend on the whole finite word; no growing-word assertion is made.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- Replace the unknown future after time `n` by the entries of `w`, followed by zeros.
Only the first `w.length` future values are read by `wordRunOutput`. -/
def wordContinuation (a : ℕ → ℕ) (n : ℕ) (w : List ℕ) (j : ℕ) : ℕ :=
  if j ≤ n then a j else w.getD (j - (n + 1)) 0

/-- The counterfactual diagonal after appending the fixed finite word `w` to the observed
prefix through time `n`. -/
def wordRunOutput (a : ℕ → ℕ) (n : ℕ) (w : List ℕ) : ℕ :=
  diag (wordContinuation a n w) (n + w.length)

/-- A fixed-word output depends only on the observed prefix. -/
theorem wordRunOutput_congr (a b : ℕ → ℕ) (n : ℕ) (w : List ℕ)
    (h : ∀ j, j ≤ n → a j = b j) :
    wordRunOutput a n w = wordRunOutput b n w := by
  have he : wordContinuation a n w = wordContinuation b n w := by
    funext j
    by_cases hj : j ≤ n <;> simp [wordContinuation, hj, h]
  simp only [wordRunOutput, he]

/-- Appending the empty word does not change the current diagonal. -/
theorem wordRunOutput_nil (a : ℕ → ℕ) (n : ℕ) :
    wordRunOutput a n [] = diag a n := by
  simp only [wordRunOutput, List.length_nil, Nat.add_zero, diag]
  apply row_congr
  intro j _ hj
  simp [wordContinuation, show j ≤ n by omega]

/-- Once the next actual input matches the head of the trial word, remove that head and
advance the observed prefix by one. -/
theorem wordRunOutput_cons_of_eq (a : ℕ → ℕ) (n r : ℕ) (w : List ℕ)
    (h : a (n + 1) = r) :
    wordRunOutput a n (r :: w) = wordRunOutput a (n + 1) w := by
  have he : wordContinuation a n (r :: w) = wordContinuation a (n + 1) w := by
    funext j
    by_cases hj : j ≤ n
    · simp [wordContinuation, hj, show j ≤ n + 1 by omega]
    · by_cases hj' : j ≤ n + 1
      · have hjEq : j = n + 1 := by omega
        subst j
        simp [wordContinuation, h]
      · have hsub : j - (n + 1) = (j - (n + 2)) + 1 := by omega
        simp [wordContinuation, hj, hj', hsub]
  simp only [wordRunOutput, he, List.length_cons]
  congr 1
  omega

/-- Any fixed word of positive-mass atoms hits infinitely many recurring predictable
opportunities. Thus recurring counterfactual escapes from that word force recurring actual
escapes. The word is fixed before the path is sampled. -/
theorem ae_frequently_wordRunOutput_imp_escape
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (w : List ℕ) (hw : ∀ r ∈ w, 0 < μ.real {ω | X 0 ω = r}) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, 2 ≤ wordRunOutput (fun j ↦ X j ω) n w) →
      ∃ᶠ n in atTop, 2 ≤ diag (fun j ↦ X j ω) n := by
  induction w with
  | nil =>
      exact Eventually.of_forall fun ω h ↦ by simpa only [wordRunOutput_nil] using h
  | cons r w ih =>
      let A : ℕ → Set Ω := fun n ↦
        {ω | 2 ≤ wordRunOutput (fun j ↦ X j ω) n (r :: w)}
      have hA : ∀ n, MeasurableSet[Filtration.natural X
          (fun i ↦ (hX i).stronglyMeasurable) n] (A n) := by
        intro n
        have hm := stronglyMeasurable_prefixFunctional_natural X hX n
          (fun a ↦ wordRunOutput a n (r :: w))
          (fun a b h ↦ wordRunOutput_congr a b n (r :: w) h)
        exact stronglyMeasurable_const.measurableSet_le hm
      have ht := ae_frequently_predictable_atom μ X hX hindep hident r
        (hw r (by simp)) A hA
      have hi := ih (fun s hs ↦ hw s (by simp [hs]))
      filter_upwards [hi, ht] with ω hiω htω
      intro hf
      have hhit := htω hf
      apply hiω
      apply frequently_atTop.2
      intro N
      obtain ⟨n, hn, he, hx⟩ := frequently_atTop.1 hhit N
      refine ⟨n + 1, by omega, ?_⟩
      change 2 ≤ wordRunOutput (fun j ↦ X j ω) n (r :: w) at he
      rwa [wordRunOutput_cons_of_eq _ n r w hx] at he

/-- A path is eventually safe under the fixed support word `w`. -/
def WordRunSafe (a : ℕ → ℕ) (w : List ℕ) : Prop :=
  ∀ᶠ n in atTop, wordRunOutput a n w ≤ 1

/-- On a path with only finitely many diagonal escapes, every fixed positive-mass support
word is eventually safe. This is the arbitrary-word strengthening of
`ae_noEscape_atomRunSafe_all`; its cutoff is allowed to depend on `w`. -/
theorem ae_noEscape_wordRunSafe_all
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      ∀ w : List ℕ, (∀ r ∈ w, 0 < μ.real {ω | X 0 ω = r}) →
        WordRunSafe (fun j ↦ X j ω) w := by
  have hall : ∀ w : List ℕ, ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      (∀ r ∈ w, 0 < μ.real {ω | X 0 ω = r}) →
        WordRunSafe (fun j ↦ X j ω) w := by
    intro w
    by_cases hw : ∀ r ∈ w, 0 < μ.real {ω | X 0 ω = r}
    · filter_upwards [ae_frequently_wordRunOutput_imp_escape μ X hX hindep hident w hw]
        with ω hω
      intro hno _
      have hfin : ¬∃ᶠ n in atTop, 2 ≤ wordRunOutput (fun j ↦ X j ω) n w := by
        intro hf
        apply hno
        exact (hω hf).mono fun n hn ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
      filter_upwards [Filter.not_frequently.mp hfin] with n hn
      omega
    · exact Eventually.of_forall fun _ _ hsupport ↦ (hw hsupport).elim
  filter_upwards [ae_all_iff.2 hall] with ω hω
  exact fun hno w hw ↦ hω w hno hw

end
end LeanFormalizations.Gilbreath
