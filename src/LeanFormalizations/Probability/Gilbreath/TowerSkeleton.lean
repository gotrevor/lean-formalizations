/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tower skeletons of a nonbinary Gilbreath entry

A deterministic analysis in the spirit of Chase–Hunter–Tao, arXiv:2607.08712,
Lemmas 3.8, 3.11 and 3.13, arranged for a sharper probability estimate.

`Tower a D i q d` records a chain of levels above the location `(i, q)`.
In each level an L-shaped path of entries, first down an antidiagonal and
then down a column, takes values in `{0, d}`; the value `d` strictly
increases from one level to the next one above it and never exceeds `D`.
The union of the level paths is a single parent/child path from the top row
to `(i, q)`.

* `tower_of_row`: every positive entry `row a i q` whose input window is
  bounded by `D` carries a tower with bottom value `row a i q`.
* `Tower.congr`: a tower at `(i, q)` depends only on the inputs `q, …, q + i`.
* `row_update_right`, `row_update_left`: changing one end input of a window by
  one changes the entry by exactly one (CHT's separation lemma).

The probability estimate is in `TowerBound.lean`.  Revealing the inputs along
the tower's own path makes every path entry cost one fresh input.
-/

namespace LeanFormalizations.Gilbreath

/-- The value `v` lies in `{0, d}`. -/
def ZeroOr (d v : ℕ) : Prop := v = 0 ∨ v = d

/-- Entries never exceed a bound on the inputs of their own window. -/
theorem row_le_of_window (a : ℕ → ℕ) (D : ℕ) :
    ∀ i j, (∀ l, j ≤ l → l ≤ j + i → a l ≤ D) → row a i j ≤ D
  | 0, j, h => h j le_rfl (by omega)
  | i + 1, j, h => by
    have h1 := row_le_of_window a D i j (fun l hl hl' ↦ h l hl (by omega))
    have h2 := row_le_of_window a D i (j + 1) (fun l hl hl' ↦ h l (by omega) (by omega))
    rw [row_succ, Nat.dist]
    omega

/-- A tower above `(i, q)` with bottom value `d` and complexity `D`.

`top`: the column `q` is `{0, d}`-valued from row `0` down to row `i`.

`level`: above the vertex `(i' + s + 1, q)` sits a vertex `(i', q + r)` with
`r ≤ s + 1` carrying a tower of strictly larger value `d' ≤ D`.  The `r`
entries on the antidiagonal below-left of `(i', q + r)` and then the
`s + 1 - r` entries of column `q` below them are `{0, d}`-valued.  These
`s + 1` entries form a parent/child path from `(i', q + r)` to
`(i' + s + 1, q)`. -/
inductive Tower (a : ℕ → ℕ) (D : ℕ) : ℕ → ℕ → ℕ → Prop
  | top (i q d : ℕ) (h : ∀ t ≤ i, ZeroOr d (row a t q)) : Tower a D i q d
  | level (i' q d d' s r : ℕ) (hr : r ≤ s + 1) (hd : d < d') (hD : d' ≤ D)
      (hup : Tower a D i' (q + r) d')
      (hanti : ∀ u < r, ZeroOr d (row a (i' + 1 + u) (q + r - 1 - u)))
      (hcol : ∀ u < s + 1 - r, ZeroOr d (row a (i' + r + 1 + u) q)) :
      Tower a D (i' + s + 1) q d

/-- The level constructor with the depth supplied by an equation. -/
theorem Tower.level' {a : ℕ → ℕ} {D i i' q d d' s r : ℕ} (hi : i = i' + s + 1)
    (hr : r ≤ s + 1) (hd : d < d') (hD : d' ≤ D)
    (hup : Tower a D i' (q + r) d')
    (hanti : ∀ u < r, ZeroOr d (row a (i' + 1 + u) (q + r - 1 - u)))
    (hcol : ∀ u < s + 1 - r, ZeroOr d (row a (i' + r + 1 + u) q)) :
    Tower a D i q d := by
  subst hi
  exact Tower.level i' q d d' s r hr hd hD hup hanti hcol

/-- Inversion of a tower into its bottom level, with subtraction-indexed depth. -/
theorem Tower.inv {a : ℕ → ℕ} {D i q d : ℕ} (h : Tower a D i q d) :
    (∀ t ≤ i, ZeroOr d (row a t q)) ∨
    ∃ s r d', s < i ∧ r ≤ s + 1 ∧ d < d' ∧ d' ≤ D ∧
      Tower a D (i - s - 1) (q + r) d' ∧
      (∀ u < r, ZeroOr d (row a (i - s - 1 + 1 + u) (q + r - 1 - u))) ∧
      (∀ u < s + 1 - r, ZeroOr d (row a (i - s - 1 + r + 1 + u) q)) := by
  cases h with
  | top _ _ _ h => exact Or.inl h
  | level i' _ _ d' s r hr hd hD hup hanti hcol =>
      right
      have he : i' + s + 1 - s - 1 = i' := by omega
      refine ⟨s, r, d', by omega, hr, hd, hD, ?_, ?_, ?_⟩
      · rw [he]; exact hup
      · rw [he]; exact hanti
      · rw [he]; exact hcol

/-- A tower depends only on the inputs in the window of its bottom vertex. -/
theorem Tower.congr {a b : ℕ → ℕ} {D i q d : ℕ} (h : Tower a D i q d)
    (hab : ∀ l, q ≤ l → l ≤ q + i → a l = b l) : Tower b D i q d := by
  induction h with
  | top i q d h =>
      refine Tower.top i q d (fun t ht ↦ ?_)
      rw [← row_congr a b t q (fun l hl hl' ↦ hab l hl (by omega))]
      exact h t ht
  | level i' q d d' s r hr hd hD hup hanti hcol ih =>
      refine Tower.level i' q d d' s r hr hd hD
        (ih (fun l hl hl' ↦ hab l (by omega) (by omega))) ?_ ?_
      · intro u hu
        rw [← row_congr a b (i' + 1 + u) (q + r - 1 - u)
          (fun l hl hl' ↦ hab l (by omega) (by omega))]
        exact hanti u hu
      · intro u hu
        rw [← row_congr a b (i' + r + 1 + u) q
          (fun l hl hl' ↦ hab l (by omega) (by omega))]
        exact hcol u hu

/-- One step of the parentage argument.  If a block and all its entries'
differences are `{0, d}`-valued, the block attains `d`, and the parent block
is bounded by `d`, then the parent block is `{0, d}`-valued and attains `d`. -/
theorem zeroOr_parent_block (x : ℕ → ℕ) (d t : ℕ) (hd : 1 ≤ d)
    (hle : ∀ u ≤ t + 1, x u ≤ d)
    (hdiff : ∀ u ≤ t, ZeroOr d (Nat.dist (x u) (x (u + 1))))
    (hatt : ∃ u ≤ t, Nat.dist (x u) (x (u + 1)) = d) :
    (∀ u ≤ t + 1, ZeroOr d (x u)) ∧ ∃ u ≤ t + 1, x u = d := by
  have hmod : ∀ u, u ≤ t + 1 → x u % d = x 0 % d := by
    intro u
    induction u with
    | zero => intro _; rfl
    | succ u ih =>
        intro hu
        rw [← ih (by omega)]
        rcases hdiff u (by omega) with h | h
        · have : x (u + 1) = x u := by
            simp only [Nat.dist] at h
            omega
          rw [this]
        · have hc : x (u + 1) = x u + d ∨ x u = x (u + 1) + d := by
            simp only [Nat.dist] at h
            omega
          rcases hc with hc | hc
          · rw [hc, Nat.add_mod_right]
          · rw [hc, Nat.add_mod_right]
  obtain ⟨u₀, hu₀, hdist⟩ := hatt
  have h1 := hle u₀ (by omega)
  have h2 := hle (u₀ + 1) (by omega)
  have hcase : (x u₀ = 0 ∧ x (u₀ + 1) = d) ∨ (x u₀ = d ∧ x (u₀ + 1) = 0) := by
    simp only [Nat.dist] at hdist
    omega
  have hzero : x 0 % d = 0 := by
    rw [← hmod u₀ (by omega)]
    rcases hcase with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, Nat.zero_mod]
    · rw [h, Nat.mod_self]
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hm : x u % d = 0 := (hmod u hu).trans hzero
    have hl := hle u hu
    rcases Nat.lt_or_ge (x u) d with hlt | hge
    · left
      rwa [Nat.mod_eq_of_lt hlt] at hm
    · right
      omega
  · rcases hcase with ⟨_, h⟩ | ⟨h, _⟩
    · exact ⟨u₀ + 1, by omega, h⟩
    · exact ⟨u₀, by omega, h⟩

/-- **Attained tower.**  A positive entry whose window inputs are bounded by
`D` is the bottom vertex of a tower of complexity `D` with its own value.
This is CHT Lemma 3.13 with a canonical path chosen inside every triangle. -/
theorem tower_of_row (a : ℕ → ℕ) (D : ℕ) :
    ∀ i q, (∀ l, q ≤ l → l ≤ q + i → a l ≤ D) → 1 ≤ row a i q →
      Tower a D i q (row a i q) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro q hD hpos
    generalize hd : row a i q = d at hpos ⊢
    have key : ∀ t, t ≤ i →
        (∀ t' ≤ t, (∀ u ≤ t', ZeroOr d (row a (i - t') (q + u))) ∧
          ∃ u ≤ t', row a (i - t') (q + u) = d) ∨ Tower a D i q d := by
      intro t
      induction t with
      | zero =>
          intro _
          left
          intro t' ht'
          obtain rfl : t' = 0 := by omega
          refine ⟨fun u hu ↦ ?_, 0, le_rfl, by simpa using hd⟩
          obtain rfl : u = 0 := by omega
          right
          simpa using hd
      | succ t iht =>
          intro hti
          rcases iht (by omega) with hinv | htow
          · by_cases hbig : ∃ u ≤ t + 1, d < row a (i - (t + 1)) (q + u)
            · right
              obtain ⟨u, hu, hgt⟩ := hbig
              refine Tower.level' (i' := i - (t + 1)) (s := t) (r := u)
                (d' := row a (i - (t + 1)) (q + u)) (by omega) hu hgt ?_ ?_ ?_ ?_
              · exact row_le_of_window a D _ _
                  (fun l hl hl' ↦ hD l (by omega) (by omega))
              · exact ih (i - (t + 1)) (by omega) (q + u)
                  (fun l hl hl' ↦ hD l (by omega) (by omega)) (by omega)
              · intro u' hu'
                have h := (hinv (t - u') (by omega)).1 (u - 1 - u') (by omega)
                rw [show i - (t - u') = i - (t + 1) + 1 + u' by omega,
                  show q + (u - 1 - u') = q + u - 1 - u' by omega] at h
                exact h
              · intro u' hu'
                have h := (hinv (t - u - u') (by omega)).1 0 (by omega)
                rw [show i - (t - u - u') = i - (t + 1) + u + 1 + u' by omega,
                  Nat.add_zero] at h
                exact h
            · left
              have hle : ∀ u ≤ t + 1, row a (i - (t + 1)) (q + u) ≤ d := by
                intro u hu
                by_contra hcon
                exact hbig ⟨u, hu, by omega⟩
              intro t' ht'
              by_cases htt : t' ≤ t
              · exact hinv t' htt
              · obtain rfl : t' = t + 1 := by omega
                have hrow : ∀ u, row a (i - t) (q + u) =
                    Nat.dist (row a (i - (t + 1)) (q + u))
                      (row a (i - (t + 1)) (q + (u + 1))) := by
                  intro u
                  rw [show i - t = i - (t + 1) + 1 by omega, row_succ]
                  rfl
                obtain ⟨hz, hat⟩ := hinv t le_rfl
                apply zeroOr_parent_block (fun u ↦ row a (i - (t + 1)) (q + u)) d t hpos hle
                · intro u hu
                  rw [← hrow u]
                  exact hz u hu
                · obtain ⟨u, hu, he⟩ := hat
                  exact ⟨u, hu, by rw [← hrow u]; exact he⟩
          · exact Or.inr htow
    rcases key i le_rfl with hinv | htow
    · refine Tower.top i q d (fun t ht ↦ ?_)
      have h := (hinv (i - t) (by omega)).1 0 (by omega)
      rw [show i - (i - t) = t by omega, Nat.add_zero] at h
      exact h
    · exact htow

/-! ### Separation: one end input moves an entry by exactly one -/

/-- Raising the right end input `m` by one moves every entry on its
antidiagonal by exactly one. -/
theorem row_update_right (a : ℕ → ℕ) (m x : ℕ) :
    ∀ k, k ≤ m → Nat.dist (row (Function.update a m (x + 1)) k (m - k))
      (row (Function.update a m x) k (m - k)) = 1 := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [Nat.dist]
  | succ k ih =>
      intro hk
      have h := ih (by omega)
      have hsame : row (Function.update a m (x + 1)) k (m - (k + 1)) =
          row (Function.update a m x) k (m - (k + 1)) := by
        apply row_congr
        intro l hl hl'
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      rw [row_succ, row_succ, hsame, show m - (k + 1) + 1 = m - k by omega]
      simp only [Nat.dist] at h ⊢
      omega

/-- Raising the left end input `l` by one moves every entry in its column by
exactly one. -/
theorem row_update_left (a : ℕ → ℕ) (l x : ℕ) :
    ∀ k, Nat.dist (row (Function.update a l (x + 1)) k l)
      (row (Function.update a l x) k l) = 1 := by
  intro k
  induction k with
  | zero => simp [Nat.dist]
  | succ k ih =>
      have hsame : row (Function.update a l (x + 1)) k (l + 1) =
          row (Function.update a l x) k (l + 1) := by
        apply row_congr
        intro j hj hj'
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      rw [row_succ, row_succ, hsame]
      simp only [Nat.dist] at ih ⊢
      omega

/-- Two values at distance one cannot both lie in `{0, d}` when `2 ≤ d`. -/
theorem not_zeroOr_of_dist_one {d v w : ℕ} (hd : 2 ≤ d) (h : Nat.dist w v = 1)
    (hv : ZeroOr d v) : ¬ZeroOr d w := by
  intro hw
  simp only [Nat.dist] at h
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> omega

end LeanFormalizations.Gilbreath
