/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.FoldRange

/-! # Exact absorption and replenishment of a binary antidiagonal suffix

Each one in a binary suffix removes one unit of excess above one; zeros
remove none. Thus its sum is an exact absorption budget, not a Lipschitz
upper bound. Once the incoming image is binary, the two fresh parity classes
produce complementary binary suffixes and their budgets sum to the length.
These are deterministic state-transition facts; recurrence of adequate
budgets along growing uniform inputs remains open.
-/

namespace LeanFormalizations.Gilbreath
open Finset

/-- Excess above one loses exactly `b` under a binary forcing value. -/
theorem dist_binary_excess (b x : ℕ) (hb : b ≤ 1) :
    Nat.dist b x - 1 = x - 1 - b := by
  simp only [Nat.dist]
  omega

/-- Exact excess after a wholly binary state. -/
theorem foldDistance_binary_excess (b : ℕ → ℕ) (x k : ℕ)
    (hb : ∀ i < k, b i ≤ 1) :
    foldDistance b x k - 1 = x - 1 - ∑ i ∈ range k, b i := by
  induction k with
  | zero => simp [foldDistance]
  | succ k ih =>
      rw [foldDistance, dist_binary_excess _ _ (hb k (by omega)),
        ih (fun i hi ↦ hb i (by omega)), sum_range_succ]
      omega

/-- Split a fold at an arbitrary depth. -/
theorem foldDistance_add_depth (b : ℕ → ℕ) (x d k : ℕ) :
    foldDistance b x (d+k) =
      foldDistance (fun i ↦ b (d+i)) (foldDistance b x d) k := by
  induction k with
  | zero => simp [foldDistance]
  | succ k ih =>
      rw [show d + (k+1) = (d+k)+1 by omega, foldDistance, ih, foldDistance]

/-- The sum of a designated state suffix. It is an absorption budget when
all its entries are binary. -/
def binaryReserve (b : ℕ → ℕ) (d k : ℕ) : ℕ :=
  ∑ i ∈ range k, b (d+i)

/-- The exact excess law for a binary suffix, after an arbitrary initial fold. -/
theorem foldDistance_binary_suffix_excess (b : ℕ → ℕ) (x d k : ℕ)
    (hb : ∀ i < k, b (d+i) ≤ 1) :
    foldDistance b x (d+k) - 1 =
      foldDistance b x d - 1 - binaryReserve b d k := by
  rw [foldDistance_add_depth, foldDistance_binary_excess _ _ _ hb]
  rfl

/-- A fresh input escapes precisely when its value at the start of the
binary suffix exceeds that suffix's reserve by at least two. -/
theorem foldDistance_escape_iff_binaryReserve (b : ℕ → ℕ) (x d k : ℕ)
    (hb : ∀ i < k, b (d+i) ≤ 1) :
    2 ≤ foldDistance b x (d+k) ↔
      binaryReserve b d k + 2 ≤ foldDistance b x d := by
  have h := foldDistance_binary_suffix_excess b x d k hb
  omega

/-- The full support's maximum excess obeys the same exact absorption law.
This includes non-collapsed entrance and exit intervals. -/
theorem foldRange_binary_suffix_excess (b : ℕ → ℕ) (M d k : ℕ)
    (hb : ∀ i < k, b (d+i) ≤ 1) :
    (foldRange b M (d+k)).2 - 1 =
      (foldRange b M d).2 - 1 - binaryReserve b d k := by
  apply le_antisymm
  ·
    have hm : (foldRange b M (d+k)).2 ∈
        (fun x ↦ foldDistance b x (d+k)) '' Set.Icc 0 M := by
      rw [foldDistance_image_Icc]
      exact ⟨foldRange_ordered b M (d+k), le_rfl⟩
    obtain ⟨x, hx, he⟩ := hm
    have hex := foldDistance_binary_suffix_excess b x d k hb
    have hbound := (foldDistance_mem_foldRange b M d x hx.2).2
    change foldDistance b x (d+k) = (foldRange b M (d+k)).2 at he
    omega
  ·
    have hm : (foldRange b M d).2 ∈
        (fun x ↦ foldDistance b x d) '' Set.Icc 0 M := by
      rw [foldDistance_image_Icc]
      exact ⟨foldRange_ordered b M d, le_rfl⟩
    obtain ⟨x, hx, he⟩ := hm
    have hex := foldDistance_binary_suffix_excess b x d k hb
    have hbound := (foldDistance_mem_foldRange b M (d+k) x hx.2).2
    change foldDistance b x d = (foldRange b M d).2 at he
    omega

/-- Exact support-level danger test using the range at the entrance to the
binary suffix. No collapse hypothesis is needed. -/
theorem foldRange_dangerous_iff_binaryReserve (b : ℕ → ℕ) (M d k : ℕ)
    (hb : ∀ i < k, b (d+i) ≤ 1) :
    2 ≤ (foldRange b M (d+k)).2 ↔
      binaryReserve b d k + 2 ≤ (foldRange b M d).2 := by
  have h := foldRange_binary_suffix_excess b M d k hb
  omega

/-- Positive control: a full tail of ones absorbs all fresh inputs through
its length plus one. The slope-two control below exceeds this exact budget. -/
theorem foldRange_allOnes_safe (k : ℕ) :
    (foldRange (fun _ ↦ 1) (k+1) k).2 ≤ 1 := by
  have h := foldRange_binary_suffix_excess (fun _ ↦ 1) (k+1) 0 k (by intros; omega)
  simp only [Nat.zero_add, binaryReserve, sum_const, card_range, smul_eq_mul,
    mul_one, foldRange] at h
  omega

/-- Opposite fresh parities remain opposite at every depth. -/
theorem foldDistance_opposite_parity (b : ℕ → ℕ) (x y i : ℕ)
    (hxy : x % 2 ≠ y % 2) :
    foldDistance b x i % 2 ≠ foldDistance b y i % 2 := by
  induction i with
  | zero => exact hxy
  | succ i ih => simp only [foldDistance, Nat.dist]; omega

/-- If two opposite-parity trajectories enter a binary suffix already binary,
their subsequent entries are complementary bits. -/
theorem foldDistance_binary_suffix_complement (b : ℕ → ℕ) (x y d k : ℕ)
    (hb : ∀ i < k, b (d+i) ≤ 1)
    (hx : foldDistance b x d ≤ 1) (hy : foldDistance b y d ≤ 1)
    (hxy : x % 2 ≠ y % 2) :
    ∀ i ≤ k, foldDistance b x (d+i) + foldDistance b y (d+i) = 1 := by
  intro i hi
  have hbx := foldDistance_binary_suffix_excess b x d i (fun j hj ↦ hb j (by omega))
  have hby := foldDistance_binary_suffix_excess b y d i (fun j hj ↦ hb j (by omega))
  have hp := foldDistance_opposite_parity b x y (d+i) hxy
  omega

/-- Quantitative replenishment: the two parity continuations split exactly
`k` units of reserve over the same `k` suffix coordinates. -/
theorem binaryReserve_parity_complement (b : ℕ → ℕ) (d k : ℕ)
    (hb : ∀ i < k, b (d+i) ≤ 1)
    (hzero : foldDistance b 0 d ≤ 1) (hone : foldDistance b 1 d ≤ 1) :
    binaryReserve (foldDistance b 0) d k +
      binaryReserve (foldDistance b 1) d k = k := by
  unfold binaryReserve
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range k, (1 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      exact foldDistance_binary_suffix_complement b 0 1 d k hb hzero hone
        (by decide) i (by simpa using (mem_range.mp hi).le)
    _ = k := by simp

/-- At least one fresh parity replenishes at least half of a binary suffix.
This is a statewise inequality, not a recurrence assertion. -/
theorem exists_parity_large_binaryReserve (b : ℕ → ℕ) (d k : ℕ)
    (hb : ∀ i < k, b (d+i) ≤ 1)
    (hzero : foldDistance b 0 d ≤ 1) (hone : foldDistance b 1 d ≤ 1) :
    ∃ p < 2, k ≤ 2 * binaryReserve (foldDistance b p) d k := by
  have h := binaryReserve_parity_complement b d k hb hzero hone
  by_cases hz : k ≤ 2 * binaryReserve (foldDistance b 0) d k
  · exact ⟨0, by omega, hz⟩
  · exact ⟨1, by omega, by omega⟩

/-- Equal-parity inputs have identical reserve after a collapsed entrance.
The later state need not be binary for this equality. -/
theorem binaryReserve_fold_eq_of_width_one (b : ℕ → ℕ) (M d k x y : ℕ)
    (hw : (foldRange b M d).2 ≤ (foldRange b M d).1 + 1)
    (hx : x ≤ M) (hy : y ≤ M) (hp : x % 2 = y % 2) :
    binaryReserve (foldDistance b x) d k =
      binaryReserve (foldDistance b y) d k := by
  unfold binaryReserve
  apply sum_congr rfl
  intro i _
  rw [foldDistance_add_depth, foldDistance_add_depth,
    foldDistance_eq_of_width_one b M d x y hw hx hy hp]

/-- Equal-parity inputs that have coalesced at depth `d` remain equal at
every later depth. This is the moving-boundary form of the width-one
collapse identity. -/
theorem foldDistance_eq_of_width_one_of_le (b : ℕ → ℕ) (M d e x y : ℕ)
    (hw : (foldRange b M d).2 ≤ (foldRange b M d).1 + 1)
    (hx : x ≤ M) (hy : y ≤ M) (hp : x % 2 = y % 2) (hde : d ≤ e) :
    foldDistance b x e = foldDistance b y e := by
  rw [show e = d + (e - d) by omega, foldDistance_add_depth,
    foldDistance_add_depth, foldDistance_eq_of_width_one b M d x y hw hx hy hp]

/-- After width-one collapse at depth `d`, equal fresh parities have the same
reserve on every later interval, even when the binary boundary has moved. -/
theorem binaryReserve_fold_eq_of_width_one_from (b : ℕ → ℕ)
    (M d e k x y : ℕ)
    (hw : (foldRange b M d).2 ≤ (foldRange b M d).1 + 1)
    (hx : x ≤ M) (hy : y ≤ M) (hp : x % 2 = y % 2) (hde : d ≤ e) :
    binaryReserve (foldDistance b x) e k =
      binaryReserve (foldDistance b y) e k := by
  unfold binaryReserve
  apply sum_congr rfl
  intro i _
  exact foldDistance_eq_of_width_one_of_le b M d (e + i) x y hw hx hy hp (by omega)

/-- A full tail of ones still cannot absorb all of a fresh linear support
of slope two. This controls the false inference from reserve density alone. -/
theorem foldRange_allOnes_linear_danger (k : ℕ) :
    2 ≤ (foldRange (fun _ ↦ 1) (2*k+2) k).2 := by
  have h := (foldRange_dangerous_iff_binaryReserve (fun _ ↦ 1)
    (2*k+2) 0 k (by intros; omega)).mpr
      (show binaryReserve (fun _ ↦ 1) 0 k + 2 ≤
        (foldRange (fun _ ↦ 1) (2*k+2) 0).2 by
          simp [binaryReserve, foldRange]; omega)
  simpa using h

/-- The dense-reserve obstruction is reachable by a supported prefix:
zeros followed by a single one. All its old state entries are binary, but
some values in a slope-two fresh support escape. -/
theorem unitSpike_binaryReserve_danger (n : ℕ) :
    (∀ i ≤ n, antidiagState (singleSpike n 1) n i = 1) ∧
      2 ≤ (foldRange (antidiagState (singleSpike n 1) n) (2*(n+1)+2) (n+1)).2 := by
  have hs : ∀ i ≤ n, antidiagState (singleSpike n 1) n i = 1 :=
    fun i hi ↦ row_singleSpike_rightEdge n 1 i hi
  refine ⟨hs, ?_⟩
  rw [foldRange_congr _ (fun _ ↦ 1) _ _ (fun i hi ↦ hs i (by omega))]
  exact foldRange_allOnes_linear_danger (n+1)

end LeanFormalizations.Gilbreath
