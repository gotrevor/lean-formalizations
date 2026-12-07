/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.ConditionalReduction
import LeanFormalizations.Probability.Gilbreath.WordTrials

/-!
# Fixed-word trials under conditional minorization

Uniform positive conditional atom bounds suffice for recurrence on predictable opportunities.
Iterating the one-step result transfers all fixed support-word safety constraints to dependent
processes. The word is fixed: this does not assert recurrence of arbitrary growing words.
-/

namespace LeanFormalizations.Gilbreath

open Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- A time-uniform minorant for conditional atom probabilities. For a reference law `ν` and
minorization constant `κ`, use `p r = κ * ν.real {r}`. Positivity is required only for the
letters used in a trial word. -/
def ConditionalAtomLowerBound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ n r : ℕ, ∀ᵐ ω ∂μ,
    p r ≤ μ[({ω | X (n + 1) ω = r}).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω

/-- An atom with uniformly positive conditional probability hits infinitely many predictable opportunities, regardless of
how sparsely or adaptively those opportunities arise. -/
theorem ae_frequently_predictable_atom_of_conditionalLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (p : ℕ → ℝ) (hminor : ConditionalAtomLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X p)
    (r : ℕ) (hr : 0 < p r) (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet[Filtration.natural X
      (fun i ↦ (hX i).stronglyMeasurable) n] (A n)) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, ω ∈ A n) →
      ∃ᶠ n in atTop, ω ∈ A n ∧ X (n + 1) ω = r := by
  let ℱ := Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)
  let s : ℕ → Set Ω
    | 0 => ∅
    | n + 1 => A n ∩ {ω | X (n + 1) ω = r}
  have hs : ∀ n, MeasurableSet[ℱ n] (s n) := by
    intro n
    cases n with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ n =>
        apply ((ℱ.mono n.le_succ) _ (hA n)).inter
        exact (Filtration.stronglyAdapted_natural
          (fun i ↦ (hX i).stronglyMeasurable) (n + 1)).measurable (measurableSet_singleton r)
  have hlevy := ae_mem_limsup_atTop_iff μ hs
  have hcond : ∀ᵐ ω ∂μ, ∀ n,
      p r * (A n).indicator (fun _ ↦ (1 : ℝ)) ω ≤
        μ[(s (n + 1)).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω :=
    ae_all_iff.2 fun n ↦ condExp_predictable_inter_lowerBound μ (ℱ.le n)
      (A n) {ω | X (n + 1) ω = r} (hA n)
      ((hX (n + 1)) (measurableSet_singleton r)) (p r) (hminor n r)
  filter_upwards [hlevy, hcond] with ω hl hc
  intro hfreq
  have hdiv : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (A k).indicator (fun _ ↦ (1 : ℝ)) ω) atTop atTop := by
    have hm : ω ∈ limsup A atTop := mem_limsup_iff_frequently_mem.2 hfreq
    rw [Set.limsup_eq_tendsto_sum_indicator_atTop (zero_lt_one (α := ℝ)) A] at hm
    exact hm
  have hdiv' := Tendsto.const_mul_atTop hr hdiv
  have hm : ω ∈ limsup s atTop := hl.2 (by
    apply tendsto_atTop_mono (fun N ↦ ?_) hdiv'
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hc k)
  have hf := mem_limsup_iff_frequently_mem.1 hm
  apply frequently_atTop.2
  intro N
  obtain ⟨m, hmN, hms⟩ := frequently_atTop.1 hf (N + 1)
  cases m with
  | zero => omega
  | succ m => exact ⟨m, by omega, hms⟩

/-- Any fixed word of uniformly conditionally positive atoms hits infinitely many recurring predictable
opportunities. Thus recurring counterfactual escapes from that word force recurring actual
escapes. The word is fixed before the path is sampled. -/
theorem ae_frequently_wordRunOutput_imp_escape_of_conditionalLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (p : ℕ → ℝ) (hminor : ConditionalAtomLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X p)
    (w : List ℕ) (hw : ∀ r ∈ w, 0 < p r) :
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
      have ht := ae_frequently_predictable_atom_of_conditionalLowerBound μ X hX p hminor r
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

/-- On a path with only finitely many diagonal escapes, every fixed conditionally minorized support
word is eventually safe. The cutoff is allowed to depend on `w`. -/
theorem ae_noEscape_wordRunSafe_all_of_conditionalLowerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (p : ℕ → ℝ) (hminor : ConditionalAtomLowerBound μ
      (Filtration.natural X (fun i ↦ (hX i).stronglyMeasurable)) X p) :
    ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      ∀ w : List ℕ, (∀ r ∈ w, 0 < p r) →
        WordRunSafe (fun j ↦ X j ω) w := by
  have hall : ∀ w : List ℕ, ∀ᵐ ω ∂μ,
      (¬∃ᶠ n in atTop, diag (fun j ↦ X j ω) n ∉ ({0, 1} : Set ℕ)) →
      (∀ r ∈ w, 0 < p r) →
        WordRunSafe (fun j ↦ X j ω) w := by
    intro w
    by_cases hw : ∀ r ∈ w, 0 < p r
    · filter_upwards [ae_frequently_wordRunOutput_imp_escape_of_conditionalLowerBound μ X hX p hminor w hw]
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
