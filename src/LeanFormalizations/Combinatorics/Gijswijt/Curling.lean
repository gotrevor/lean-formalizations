/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The curling number

The curling number of a finite string `S` is the largest `k` with `S = X Y^k`, `Y` nonempty
(van de Bult, Gijswijt, Linderman, Sloane, Wilks, *A slow-growing sequence defined by an unusual
recurrence*, JIS 10 (2007)).  Following van de Pol (*The growth rate of Gijswijt's sequence*,
JIS 28 (2025)) we set `curl [] = 1`, which makes Gijswijt's recurrence uniform from the empty
string.

`curl` is computable: it works on the reversed list, counting how often the length-`ℓ` head
repeats, and takes the best `ℓ`.
-/

namespace LeanFormalizations.Gijswijt

/-- How many times `y` repeats at the front of `r` (`0` if `y = []`). -/
def reps (y : List ℕ) (r : List ℕ) : ℕ :=
  if h : y ≠ [] ∧ y <+: r then
    1 + reps y (r.drop y.length)
  else 0
termination_by r.length
decreasing_by
  have := List.length_pos_of_ne_nil h.1
  have := h.2.length_le
  simp only [List.length_drop]
  omega

/-- The curling number of `l`: the largest `k` such that `l` ends in `k` copies of some nonempty
block.  By convention `curl [] = 1`. -/
def curl (l : List ℕ) : ℕ :=
  let r := l.reverse
  ((List.range r.length).map fun i => reps (r.take (i + 1)) r).foldl max 1

/-- The specification: `l` can be written `X ++ Y^k` with `Y ≠ []`. -/
def EndsInPower (l : List ℕ) (k : ℕ) : Prop :=
  ∃ X Y : List ℕ, Y ≠ [] ∧ l = X ++ (List.replicate k Y).flatten

/-- Unfolding equation for `reps`. -/
theorem reps_eq (y r : List ℕ) :
    reps y r = if y ≠ [] ∧ y <+: r then 1 + reps y (r.drop y.length) else 0 := by
  rw [reps]
  split_ifs <;> rfl

/-- `y` repeats at least `k` times at the front of `r` iff `y^k` is a prefix of `r`. -/
theorem le_reps_iff {y : List ℕ} (hy : y ≠ []) (k : ℕ) (r : List ℕ) :
    k ≤ reps y r ↔ (List.replicate k y).flatten <+: r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [reps_eq]
    by_cases hp : y <+: r
    · obtain ⟨t, rfl⟩ := hp
      simp only [ne_eq, hy, not_false_eq_true, List.prefix_append, and_self, ↓reduceIte,
        List.drop_left, List.replicate_succ, List.flatten_cons, List.prefix_append_right_inj]
      rw [← ih]
      omega
    · simp only [ne_eq, hy, not_false_eq_true, hp, and_false, ↓reduceIte, nonpos_iff_eq_zero,
        Nat.add_one_ne_zero, false_iff]
      intro h
      apply hp
      rw [List.replicate_succ, List.flatten_cons] at h
      exact (List.prefix_append _ _).trans h

theorem le_foldl_max (L : List ℕ) (a : ℕ) : a ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => exact (le_max_left a x).trans (ih _)

theorem mem_le_foldl_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) (a : ℕ) : x ≤ L.foldl max a := by
  induction L generalizing a with
  | nil => simp at hx
  | cons z L ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right a x).trans (le_foldl_max _ _)
    · exact ih hx _

theorem foldl_max_eq_or_mem (L : List ℕ) (a : ℕ) : L.foldl max a = a ∨ L.foldl max a ∈ L := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max a x) with h | h
    · rw [h]
      rcases max_choice a x with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h)

theorem reverse_flatten_replicate (k : ℕ) (Y : List ℕ) :
    (List.replicate k Y).flatten.reverse = (List.replicate k Y.reverse).flatten := by
  simp [List.reverse_flatten, List.map_replicate, List.reverse_replicate]

/-- `EndsInPower` read on the reversed list. -/
theorem endsInPower_iff {l : List ℕ} {k : ℕ} :
    EndsInPower l k ↔ ∃ y : List ℕ, y ≠ [] ∧ (List.replicate k y).flatten <+: l.reverse := by
  constructor
  · rintro ⟨X, Y, hY, rfl⟩
    refine ⟨Y.reverse, by simpa using hY, ?_⟩
    rw [List.reverse_append, reverse_flatten_replicate]
    exact List.prefix_append _ _
  · rintro ⟨y, hy, t, ht⟩
    refine ⟨t.reverse, y.reverse, by simpa using hy, ?_⟩
    rw [← List.reverse_reverse l, ← ht, List.reverse_append, reverse_flatten_replicate]

theorem curl_ge {l : List ℕ} {k : ℕ} (h : EndsInPower l k) : k ≤ curl l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  obtain ⟨y, hy, hpre⟩ := endsInPower_iff.1 h
  have hyr : y <+: l.reverse := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [zero_add, List.replicate_succ, List.flatten_cons] at hpre
    exact (List.prefix_append _ _).trans hpre
  have hlen := hyr.length_le
  have hypos := List.length_pos_of_ne_nil hy
  have htake : l.reverse.take (y.length - 1 + 1) = y := by
    rw [Nat.sub_add_cancel hypos]
    exact (List.prefix_iff_eq_take.1 hyr).symm
  unfold curl
  refine le_trans ?_ (mem_le_foldl_max (List.mem_map.2 ⟨y.length - 1, ?_, rfl⟩) 1)
  · rw [htake]
    exact (le_reps_iff hy k _).2 hpre
  · rw [List.mem_range]
    omega

/-- `curl` meets its specification on nonempty lists. -/
theorem curl_isGreatest {l : List ℕ} (hl : l ≠ []) :
    IsGreatest {k | EndsInPower l k} (curl l) := by
  refine ⟨?_, fun k hk => curl_ge hk⟩
  show EndsInPower l (curl l)
  have hr : l.reverse ≠ [] := by simpa using hl
  unfold curl
  rcases foldl_max_eq_or_mem
      ((List.range l.reverse.length).map fun i => reps (l.reverse.take (i + 1)) l.reverse) 1
    with h | h
  · rw [h]
    exact ⟨[], l, hl, by simp⟩
  · obtain ⟨i, hi, hmem⟩ := List.mem_map.1 h
    rw [← hmem]
    have hy : l.reverse.take (i + 1) ≠ [] := by
      simp [List.take_eq_nil_iff, hr]
    exact endsInPower_iff.2 ⟨_, hy, (le_reps_iff hy _ _).1 le_rfl⟩

theorem one_le_curl (l : List ℕ) : 1 ≤ curl l := le_foldl_max _ _

/-- van de Pol, Lemma 3: a longer string ending in `T` has curling number at least `curl T`. -/
theorem curl_le_of_suffix {S T : List ℕ} (h : T <:+ S) (hT : T ≠ []) : curl T ≤ curl S := by
  obtain ⟨X, Y, hY, hT'⟩ := (curl_isGreatest hT).1
  obtain ⟨Z, rfl⟩ := h
  exact curl_ge ⟨Z ++ X, Y, hY, by rw [List.append_assoc, ← hT']⟩

end LeanFormalizations.Gijswijt
