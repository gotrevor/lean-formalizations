/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.Reduction

/-!
# Two-step antidiagonal dynamics

The sum of an antidiagonal loses its geometry. `foldDistance` retains the whole state and
computes the next antidiagonal. Its stability estimate lets a hypothetical two-zero echo
certify an escape for nearby fresh inputs. The geometric obstruction to one-step tracking
has a large two-zero echo, even though its entire scalar-safe interval avoids the first escape.
-/

namespace LeanFormalizations.Gilbreath

/-- Walk down the next antidiagonal, starting at the fresh top-row value `x`. -/
def foldDistance (b : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => Nat.dist (b i) (foldDistance b x i)

/-- The full old antidiagonal, in top-to-bottom order. Values beyond `n` are unused. -/
def antidiagState (a : ℕ → ℕ) (n i : ℕ) : ℕ := row a i (n - i)

/-- The fold recurrence is exactly the transition to the next antidiagonal. -/
theorem foldDistance_antidiagState (a : ℕ → ℕ) (n i : ℕ) (hi : i ≤ n + 1) :
    foldDistance (antidiagState a n) (a (n + 1)) i = row a i (n + 1 - i) := by
  induction i with
  | zero => simp [foldDistance]
  | succ i ih =>
      rw [foldDistance, ih (by omega), row_succ]
      congr 1
      · simp only [antidiagState]
        congr 1 <;> omega
      · congr 1 <;> omega

/-- The final output of the fold is the next diagonal entry. -/
theorem foldDistance_eq_diag (a : ℕ → ℕ) (n : ℕ) :
    foldDistance (antidiagState a n) (a (n + 1)) (n + 1) = diag a (n + 1) := by
  simpa [diag] using foldDistance_antidiagState a n (n + 1) le_rfl

/-- Absolute difference is stable under perturbation of both arguments. -/
theorem nat_dist_dist_le (a b c d : ℕ) :
    Nat.dist (Nat.dist a b) (Nat.dist c d) ≤ Nat.dist a c + Nat.dist b d := by
  simp only [Nat.dist]
  omega

/-- Perturbing a state costs the sum of the coordinate errors; perturbing the fresh input
costs only its own error, regardless of the depth of the fold. -/
theorem foldDistance_stability (b c : ℕ → ℕ) (x y i : ℕ) :
    Nat.dist (foldDistance b x i) (foldDistance c y i) ≤
      Nat.dist x y + ∑ j ∈ Finset.range i, Nat.dist (b j) (c j) := by
  induction i with
  | zero => simp [foldDistance]
  | succ i ih =>
      rw [foldDistance, foldDistance, Finset.sum_range_succ]
      have h := nat_dist_dist_le (b i) (foldDistance b x i) (c i) (foldDistance c y i)
      omega

/-- A fixed antidiagonal folds the fresh input with Lipschitz constant one. -/
theorem foldDistance_input_stability (b : ℕ → ℕ) (x y i : ℕ) :
    Nat.dist (foldDistance b x i) (foldDistance b y i) ≤ Nat.dist x y := by
  simpa using foldDistance_stability b b x y i

/-- A depth-`i` fold only reads the first `i` old-state entries. -/
theorem foldDistance_congr (b c : ℕ → ℕ) (x i : ℕ)
    (h : ∀ j, j < i → b j = c j) :
    foldDistance b x i = foldDistance c x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [foldDistance, foldDistance, h i (by omega), ih (fun j hj ↦ h j (by omega))]

/-- Preserve the prefix through `n`, then append `x` and `y` (the later tail is immaterial). -/
def appendPair (a : ℕ → ℕ) (n x y j : ℕ) : ℕ :=
  if j ≤ n then a j else if j = n + 1 then x else y

/-- The two-step diagonal produced by a full antidiagonal state and two fresh inputs. -/
def twoStepOutput (b : ℕ → ℕ) (n x y : ℕ) : ℕ :=
  foldDistance (foldDistance b x) y (n + 2)

/-- The first full state after appending two inputs. -/
theorem appendPair_first_state (a : ℕ → ℕ) (n x y i : ℕ) (hi : i ≤ n + 1) :
    foldDistance (antidiagState a n) x i =
      row (appendPair a n x y) i (n + 1 - i) := by
  let a' := appendPair a n x y
  have hx : a' (n + 1) = x := by simp [a', appendPair]
  have hstate : ∀ j, j ≤ n → antidiagState a n j = antidiagState a' n j := by
    intro j hj
    apply row_congr
    intro t ht ht'
    simp [a', appendPair, show t ≤ n by omega]
  change foldDistance (antidiagState a n) x i = row a' i (n + 1 - i)
  rw [foldDistance_congr _ (antidiagState a' n) x i
    (fun j hj ↦ hstate j (by omega)), ← hx]
  exact foldDistance_antidiagState a' n i hi

/-- The second full state after appending two inputs, including all its mass coordinates. -/
theorem appendPair_second_state (a : ℕ → ℕ) (n x y i : ℕ) (hi : i ≤ n + 2) :
    foldDistance (foldDistance (antidiagState a n) x) y i =
      row (appendPair a n x y) i (n + 2 - i) := by
  let a' := appendPair a n x y
  have hy : a' (n + 2) = y := by simp [a', appendPair, show n + 2 ≠ n + 1 by omega]
  change foldDistance (foldDistance (antidiagState a n) x) y i = row a' i (n + 2 - i)
  rw [foldDistance_congr _ (antidiagState a' (n + 1)) y i
    (fun j hj ↦ appendPair_first_state a n x y j (by omega)), ← hy]
  exact foldDistance_antidiagState a' (n + 1) i hi

/-- The state computation agrees with the actual diagonal after appending two inputs. -/
theorem twoStepOutput_eq_diag (a : ℕ → ℕ) (n x y : ℕ) :
    twoStepOutput (antidiagState a n) n x y = diag (appendPair a n x y) (n + 2) := by
  simpa [twoStepOutput, diag] using appendPair_second_state a n x y (n + 2) le_rfl

/-- Two-step sensitivity: the first input is used in all `n+2` entries of the intermediate
state, while the second input still has Lipschitz constant one. -/
theorem twoStepOutput_stability (b : ℕ → ℕ) (n x y u v : ℕ) :
    Nat.dist (twoStepOutput b n x y) (twoStepOutput b n u v) ≤
      (n + 2) * Nat.dist x u + Nat.dist y v := by
  have h := foldDistance_stability (foldDistance b x) (foldDistance b u) y v (n + 2)
  have hs : (∑ j ∈ Finset.range (n + 2),
      Nat.dist (foldDistance b x j) (foldDistance b u j)) ≤
      (n + 2) * Nat.dist x u := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (n + 2), Nat.dist x u :=
        Finset.sum_le_sum fun j _ ↦ foldDistance_input_stability b x u j
      _ = _ := by simp
  change Nat.dist (twoStepOutput b n x y) (twoStepOutput b n u v) ≤ _ at h
  omega

/-- A large hypothetical two-zero echo forces an actual escape for nearby new inputs. -/
theorem twoStepOutput_escape_of_zero_echo (b : ℕ → ℕ) (n x y : ℕ)
    (h : (n + 2) * x + y + 2 ≤ twoStepOutput b n 0 0) :
    2 ≤ twoStepOutput b n x y := by
  have hs := twoStepOutput_stability b n x y 0 0
  simp only [Nat.dist_zero_right] at hs
  unfold Nat.dist at hs
  omega

/-- The geometric prefix followed by two specified fresh inputs. -/
def geometricPair (n x y : ℕ) : ℕ → ℕ := appendPair geometricNoEscape n x y

/-- The first zero after the geometric prefix leaves another reversed geometric state. -/
theorem foldDistance_geometric_zero (n i : ℕ) (hi : i ≤ n) :
    foldDistance (antidiagState geometricNoEscape n) 0 (i + 1) = 2 ^ (n - i) - 1 := by
  induction i with
  | zero => simp [foldDistance, antidiagState, geometricNoEscape, Nat.dist_zero_right]
  | succ i ih =>
      rw [foldDistance, ih (by omega), antidiagState, row_geometricNoEscape_succ]
      have hp : 1 ≤ 2 ^ (n - (i + 1)) := one_le_pow₀ (by omega)
      have he : n - i = (n - (i + 1)) + 1 := by omega
      rw [he, pow_succ, Nat.dist]
      omega

/-- Along the second zero transition the remaining geometric mass decreases monotonically,
leaving a linear residue at the diagonal. -/
theorem foldDistance_geometric_two_zeros (n i : ℕ) (hi : i ≤ n) :
    foldDistance (foldDistance (antidiagState geometricNoEscape n) 0) 0 (i + 2) =
      2 ^ (n - i) + i - 1 := by
  induction i with
  | zero =>
      simp [foldDistance, antidiagState, geometricNoEscape,
        Nat.dist_zero_right, Nat.dist_zero_left]
  | succ i ih =>
      rw [show i + 1 + 2 = (i + 2) + 1 by omega, foldDistance, ih (by omega),
        show i + 2 = (i + 1) + 1 by omega, foldDistance_geometric_zero n (i + 1) hi]
      have hp : 1 ≤ 2 ^ (n - (i + 1)) := one_le_pow₀ (by omega)
      have he : n - i = (n - (i + 1)) + 1 := by omega
      rw [he, pow_succ, Nat.dist]
      omega

/-- **Two-step echo at the maximally permissive state.** Although every subthreshold first
input avoids an immediate escape, appending two zeros yields diagonal value exactly `n`. -/
theorem diag_geometricPair_zero_zero (n : ℕ) :
    diag (geometricPair n 0 0) (n + 2) = n := by
  rw [geometricPair, ← twoStepOutput_eq_diag, twoStepOutput]
  simpa using foldDistance_geometric_two_zeros n n le_rfl

/-- After a zero at the geometric state, any second input `y ≤ n-2` still forces an escape.
This uses only a single fixed atom for the first input, rather than counting safe values. -/
theorem geometricPair_zero_small_escape (n y : ℕ) (hy : y + 2 ≤ n) :
    2 ≤ diag (geometricPair n 0 y) (n + 2) := by
  have he : twoStepOutput (antidiagState geometricNoEscape n) n 0 0 = n := by
    rw [twoStepOutput_eq_diag]
    exact diag_geometricPair_zero_zero n
  have h := twoStepOutput_escape_of_zero_echo (antidiagState geometricNoEscape n) n 0 y
    (by simpa [he] using hy)
  simpa [twoStepOutput_eq_diag, geometricPair] using h

/-- The bounded-pair strengthening of the two-zero geometric echo. Proved as
`geometricBoundedPairEscape` in `GeometricEscape.lean`. The arbitrary-state block crux
remains open; this node only concerns the geometric prefix. -/
def GeometricBoundedPairEscape : Prop :=
  ∀ n M x y : ℕ, 4 * (M + 1) ≤ n → x ≤ M → y ≤ M →
    2 ≤ diag (geometricPair n x y) (n + 2)

end LeanFormalizations.Gilbreath
