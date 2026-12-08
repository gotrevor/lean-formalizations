/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.BlockDynamics

/-! # Exact interval propagation for a fresh input

Absolute difference sends an integer interval to an integer interval. The
recurrence below tracks its exact endpoints in linear time, without enumerating
fresh inputs. Once the width is one, the two outputs are determined by parity.
No independence or identical-distribution hypothesis is used here.
-/
namespace LeanFormalizations.Gilbreath

/-- Least value of `|b-x|` for `l ≤ x ≤ u` (when the interval is nonempty). -/
def distRangeLo (b l u : ℕ) : ℕ := max (l-b) (b-u)

/-- Greatest value of `|b-x|` on the same interval. -/
def distRangeHi (b l u : ℕ) : ℕ := max (Nat.dist b l) (Nat.dist b u)

/-- Every integer between the computed endpoints is attained. -/
theorem dist_image_Icc (b l u : ℕ) (hlu : l ≤ u) :
    (fun x ↦ Nat.dist b x) '' Set.Icc l u =
      Set.Icc (distRangeLo b l u) (distRangeHi b l u) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc, distRangeLo, distRangeHi, Nat.dist]
  constructor
  · rintro ⟨x, ⟨hl, hu⟩, rfl⟩
    omega
  · intro hy
    by_cases h : b+y ≤ u
    · refine ⟨b+y, ⟨?_, h⟩, ?_⟩ <;> omega
    · refine ⟨b-y, ⟨?_, ?_⟩, ?_⟩ <;> omega

/-- Exact output range after `i` old antidiagonal entries, starting at `0..M`. -/
def foldRange (b : ℕ → ℕ) (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, M)
  | i+1 => let p := foldRange b M i
      (distRangeLo (b i) p.1 p.2, distRangeHi (b i) p.1 p.2)

/-- The tracked interval stays nonempty. -/
theorem foldRange_ordered (b : ℕ → ℕ) (M i : ℕ) :
    (foldRange b M i).1 ≤ (foldRange b M i).2 := by
  induction i with
  | zero => simp [foldRange]
  | succ i ih =>
    simpa only [foldRange, distRangeLo, distRangeHi, Nat.dist] using
      (show max ((foldRange b M i).1-b i) (b i-(foldRange b M i).2) ≤
        max (b i-(foldRange b M i).1 + ((foldRange b M i).1-b i))
          (b i-(foldRange b M i).2 + ((foldRange b M i).2-b i)) by omega)

/-- Exact image theorem, not just an enclosure. -/
theorem foldDistance_image_Icc (b : ℕ → ℕ) (M i : ℕ) :
    (fun x ↦ foldDistance b x i) '' Set.Icc 0 M =
      Set.Icc (foldRange b M i).1 (foldRange b M i).2 := by
  induction i with
  | zero => simp [foldDistance, foldRange]
  | succ i ih =>
    calc
      _ = (fun y ↦ Nat.dist (b i) y) ''
          ((fun x ↦ foldDistance b x i) '' Set.Icc 0 M) := by
            rw [Set.image_image]
            rfl
      _ = _ := by rw [ih, dist_image_Icc _ _ _ (foldRange_ordered b M i)]; rfl

/-- A concrete fresh input lies between the tracked endpoints. -/
theorem foldDistance_mem_foldRange (b : ℕ → ℕ) (M i x : ℕ) (hx : x ≤ M) :
    (foldRange b M i).1 ≤ foldDistance b x i ∧
      foldDistance b x i ≤ (foldRange b M i).2 := by
  have : foldDistance b x i ∈ (fun x ↦ foldDistance b x i) '' Set.Icc 0 M :=
    ⟨x, ⟨Nat.zero_le _, hx⟩, rfl⟩
  rwa [foldDistance_image_Icc] at this

/-- All possible fresh inputs are safe exactly when the upper endpoint is binary. -/
theorem foldRange_safe_iff (b : ℕ → ℕ) (M i : ℕ) :
    (∀ x ≤ M, foldDistance b x i ≤ 1) ↔ (foldRange b M i).2 ≤ 1 := by
  constructor
  · intro h
    have : (foldRange b M i).2 ∈
        (fun x ↦ foldDistance b x i) '' Set.Icc 0 M := by
      rw [foldDistance_image_Icc]
      exact ⟨foldRange_ordered b M i, le_rfl⟩
    obtain ⟨x, hx, he⟩ := this
    exact he ▸ h x hx.2
  · intro h x hx
    exact (foldDistance_mem_foldRange b M i x hx).2.trans h

/-- All possible fresh inputs escape exactly when the lower endpoint exceeds one. -/
theorem foldRange_forced_escape_iff (b : ℕ → ℕ) (M i : ℕ) :
    (∀ x ≤ M, 2 ≤ foldDistance b x i) ↔ 2 ≤ (foldRange b M i).1 := by
  constructor
  · intro h
    have : (foldRange b M i).1 ∈
        (fun x ↦ foldDistance b x i) '' Set.Icc 0 M := by
      rw [foldDistance_image_Icc]
      exact ⟨le_rfl, foldRange_ordered b M i⟩
    obtain ⟨x, hx, he⟩ := this
    exact he ▸ h x hx.2
  · intro h x hx
    exact h.trans (foldDistance_mem_foldRange b M i x hx).1

/-- Parity of the fresh input is the only possible distinction after width-one collapse. -/
theorem foldDistance_same_parity (b : ℕ → ℕ) (x y i : ℕ) (hxy : x % 2 = y % 2) :
    foldDistance b x i % 2 = foldDistance b y i % 2 := by
  induction i with
  | zero => exact hxy
  | succ i ih => simp only [foldDistance, Nat.dist]; omega

/-- Once all fresh inputs fit in two adjacent values, equal-parity inputs coalesce exactly. -/
theorem foldDistance_eq_of_width_one (b : ℕ → ℕ) (M i x y : ℕ)
    (hwidth : (foldRange b M i).2 ≤ (foldRange b M i).1 + 1)
    (hx : x ≤ M) (hy : y ≤ M) (hxy : x % 2 = y % 2) :
    foldDistance b x i = foldDistance b y i := by
  have h₁ := foldDistance_mem_foldRange b M i x hx
  have h₂ := foldDistance_mem_foldRange b M i y hy
  have hp := foldDistance_same_parity b x y i hxy
  omega

/-- After width-one collapse, it suffices to evaluate fresh inputs zero and one. -/
theorem foldDistance_eq_parity_representative (b : ℕ → ℕ) (M i x : ℕ)
    (hwidth : (foldRange b M i).2 ≤ (foldRange b M i).1 + 1) (hx : x ≤ M) :
    foldDistance b x i = foldDistance b (x % 2) i := by
  apply foldDistance_eq_of_width_one b M i x (x % 2) hwidth hx
  · exact (Nat.mod_le _ _).trans hx
  · simp

/-- One absolute-difference fold never increases interval width. -/
theorem distRange_width_le (b l u : ℕ) (hlu : l ≤ u) :
    distRangeHi b l u - distRangeLo b l u ≤ u-l := by
  simp only [distRangeHi, distRangeLo, Nat.dist]
  omega

/-- Collapse persists through every subsequent fold. -/
theorem foldRange_width_antitone (b : ℕ → ℕ) (M : ℕ) :
    Antitone (fun i ↦ (foldRange b M i).2 - (foldRange b M i).1) := by
  apply antitone_nat_of_succ_le
  intro i
  exact distRange_width_le (b i) _ _ (foldRange_ordered b M i)

/-- Exact dangerous-state test after width-one collapse. -/
theorem foldRange_dangerous_iff (b : ℕ → ℕ) (M i : ℕ) (hM : 1 ≤ M)
    (hw : (foldRange b M i).2 ≤ (foldRange b M i).1+1) :
    2 ≤ (foldRange b M i).2 ↔
      2 ≤ foldDistance b 0 i ∨ 2 ≤ foldDistance b 1 i := by
  constructor
  · intro h
    have hm : (foldRange b M i).2 ∈
        (fun x ↦ foldDistance b x i) '' Set.Icc 0 M := by
      rw [foldDistance_image_Icc]
      exact ⟨foldRange_ordered b M i, le_rfl⟩
    obtain ⟨x, hx, he⟩ := hm
    change foldDistance b x i = (foldRange b M i).2 at he
    have hr := foldDistance_eq_parity_representative b M i x hw hx.2
    have hp : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hp with hp | hp
    · left; rw [← he, hr, hp] at h; exact h
    · right; rw [← he, hr, hp] at h; exact h
  · rintro (h | h)
    · exact h.trans (foldDistance_mem_foldRange b M i 0 (Nat.zero_le _)).2
    · exact h.trans (foldDistance_mem_foldRange b M i 1 hM).2

/-- The endpoint computation only reads the designated old-state prefix. -/
theorem foldRange_congr (b c : ℕ → ℕ) (M i : ℕ)
    (h : ∀ j, j < i → b j = c j) : foldRange b M i = foldRange c M i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [foldRange, ih (fun j hj ↦ h j (by omega)), h i (by omega)]

/-- Equality of top-row prefixes gives equality of the full relevant antidiagonal. -/
theorem antidiagState_congr_prefix (a a' : ℕ → ℕ) (n i : ℕ) (hi : i ≤ n)
    (h : ∀ j ≤ n, a j = a' j) : antidiagState a n i = antidiagState a' n i := by
  apply row_congr
  intro j hj hj'
  exact h j (by omega)

/-- A safe interval can hide all fresh escape opportunities even with very
large antidiagonal mass. This exact state is reachable from the prefix [0,1,3]. -/
theorem foldRange_geometric_control :
    foldRange (antidiagState geometricNoEscape 2) 7 3 = (0,1) ∧
      antidiag geometricNoEscape 2 = 6 := by decide

/-- A forced escape can occur below the scalar spike threshold. The state is
reachable from [6,2,2]; every fresh value 0..4 escapes, although the mass is six. -/
theorem foldRange_interior_escape_control :
    foldRange (antidiagState (fun j ↦ if j = 0 then 6 else 2) 2) 4 3 = (2,4) ∧
      antidiag (fun j ↦ if j = 0 then 6 else 2) 2 = 6 := by decide

/-- The spike inequality is sufficient, not necessary: a supported fresh
input can escape strictly below the entire old antidiagonal mass. -/
theorem not_spike_necessary_for_escape :
    ¬ (∀ (a : ℕ → ℕ) (n x : ℕ),
      2 ≤ foldDistance (antidiagState a n) x (n+1) → antidiag a n + 2 ≤ x) := by
  intro h
  have he : 2 ≤ foldDistance
      (antidiagState (fun j ↦ if j = 0 then 6 else 2) 2) 0 3 := by decide
  have hm := h (fun j ↦ if j = 0 then 6 else 2) 2 0 he
  omega

end LeanFormalizations.Gilbreath
