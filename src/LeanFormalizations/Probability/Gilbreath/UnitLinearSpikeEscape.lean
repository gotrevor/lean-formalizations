/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.SparseSpikeEscape
import LeanFormalizations.Probability.Gilbreath.BinaryReserve

/-! # A single fair bit saves half the binary antidiagonal budget

Before a sparse spike, the two possible final binary inputs produce
complementary entries throughout the binary part of the next antidiagonal.
One of them therefore saves half that part's worst-case mass. This is a
deterministic two-choice statement; the probability upgrade is separate.
-/

namespace LeanFormalizations.Gilbreath
open Finset Filter
open scoped Classical

/-- The mass of the next antidiagonal if its fresh input is `p`. -/
def nextAntidiagMass (a : ℕ → ℕ) (n p : ℕ) : ℕ :=
  ∑ i ∈ range (n + 2), foldDistance (antidiagState a n) p i

theorem nextAntidiagMass_actual (a : ℕ → ℕ) (n : ℕ) :
    nextAntidiagMass a n (a (n + 1)) = antidiag a (n + 1) := by
  unfold nextAntidiagMass antidiag
  apply sum_congr rfl
  intro i hi
  exact foldDistance_antidiagState a n i (by have := mem_range.mp hi; omega)

theorem nextAntidiagMass_congr (a b : ℕ → ℕ) (n p : ℕ)
    (hab : ∀ j ≤ n, a j = b j) :
    nextAntidiagMass a n p = nextAntidiagMass b n p := by
  apply sum_congr rfl
  intro i hi
  apply foldDistance_congr
  intro j hj
  exact antidiagState_congr_prefix a b n j (by have := mem_range.mp hi; omega) hab

/-- Maximum principle for a finite fold. -/
theorem foldDistance_le_of_prefix (b : ℕ → ℕ) (M p k : ℕ)
    (hp : p ≤ M) (hb : ∀ i < k, b i ≤ M) :
    foldDistance b p k ≤ M := by
  induction k with
  | zero => exact hp
  | succ k ih =>
      have h := ih (fun i hi ↦ hb i (by omega))
      have h' := hb k (by omega)
      simp only [foldDistance, Nat.dist]
      omega

/-- One of the two final bits saves half the binary portion of the next
antidiagonal. The remaining `m+1` entries pay only their maximum bound. -/
theorem exists_bit_nextAntidiagMass_le (a : ℕ → ℕ) (n m M : ℕ)
    (hm : m ≤ n + 1) (hMpos : 1 ≤ M)
    (hM : ∀ j ≤ n, a j ≤ M)
    (hb : ∀ j, m ≤ j → j ≤ n → a j ≤ 1) :
    ∃ p < 2, 2 * nextAntidiagMass a n p ≤
      2 * ((m + 1) * M) + (n + 1 - m) := by
  let b := antidiagState a n
  let k := n + 1 - m
  have hb' : ∀ i < k, b i ≤ 1 := by
    intro i hi
    exact row_le_of_interval a 1 i (n-i) (fun j hj hu ↦ hb j (by omega) (by omega))
  have hc := binaryReserve_parity_complement b 0 k
    (by simpa using hb') (by simp [foldDistance]) (by simp [foldDistance])
  have hex : ∃ p < 2, 2 * binaryReserve (foldDistance b p) 0 k ≤ k := by
    by_cases h : 2 * binaryReserve (foldDistance b 0) 0 k ≤ k
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, by omega⟩
  obtain ⟨p, hp, hsmall⟩ := hex
  refine ⟨p, hp, ?_⟩
  have htail : (∑ i ∈ range (m+1), foldDistance b p (k+i)) ≤ (m+1)*M := by
    calc
      _ ≤ ∑ _i ∈ range (m+1), M := by
        apply sum_le_sum
        intro i hi
        apply foldDistance_le_of_prefix b M p (k+i) (by omega)
        intro j hj
        exact row_le_of_interval a M j (n-j) (fun l _ hl ↦ hM l (by
          have := mem_range.mp hi
          dsimp [k] at hj
          omega))
      _ = _ := by simp
  have hsplit : nextAntidiagMass a n p =
      binaryReserve (foldDistance b p) 0 k +
      ∑ i ∈ range (m+1), foldDistance b p (k+i) := by
    unfold nextAntidiagMass binaryReserve
    simp only [zero_add]
    rw [show n+2 = k+(m+1) by dsimp [k]; omega, sum_range_add]
  rw [hsplit]
  dsimp [k] at hsmall htail ⊢
  omega

/-- Offset exactly equal to the index at the original sparse spike times. -/
noncomputable def unitLinearSpikeOffset (n : ℕ) : ℕ :=
  if n ∈ Set.range sparseSpikeTime then n else 0

noncomputable def unitLinearSpikeInput (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  unitLinearSpikeOffset n + b n

@[simp] theorem unitLinearSpikeOffset_time (k : ℕ) :
    unitLinearSpikeOffset (sparseSpikeTime k) = sparseSpikeTime k := by
  simp [unitLinearSpikeOffset]

theorem unitLinearSpikeInput_le (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 1) (n : ℕ) :
    unitLinearSpikeInput b n ≤ n + 1 := by
  have := hb n
  unfold unitLinearSpikeInput unitLinearSpikeOffset
  split_ifs <;> omega

/-- At an opportunity, bit `p` immediately before the spike suffices for
escape, independently of the bit added to the spike itself. -/
def UnitLinearSpikeOpportunity (b : ℕ → ℕ) (n p : ℕ) : Prop :=
  n + 2 ∈ Set.range sparseSpikeTime ∧
    unitLinearSpikeOffset (n+1) = 0 ∧
    nextAntidiagMass (unitLinearSpikeInput b) n p ≤ n

/-- Every scheduled spike after the first offers at least one successful
choice of the preceding bit, whatever the already observed binary prefix. -/
theorem unitLinearSpikeInput_opportunity (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 1) (k : ℕ) :
    ∃ p < 2, UnitLinearSpikeOpportunity b (sparseSpikeTime (k+1)-2) p := by
  let t := sparseSpikeTime k
  let n := sparseSpikeTime (k+1)-2
  have ht : 2 ≤ t := sparseSpikeTime_strictMono.monotone (Nat.zero_le k)
  have hnext : sparseSpikeTime (k+1) = 4*(t+1)^2 := rfl
  have hn : n+2 = 4*(t+1)^2 := by
    dsimp [n]
    rw [hnext, Nat.sub_add_cancel (by nlinarith : 2 ≤ 4*(t+1)^2)]
  have htn : t+1 ≤ n := by nlinarith
  have hold : ∀ j, j < n+2 → unitLinearSpikeOffset j ≤ t := by
    intro j hj
    unfold unitLinearSpikeOffset
    split_ifs with h
    · obtain ⟨l, rfl⟩ := h
      have hl : l ≤ k := by
        by_contra hh
        have h := sparseSpikeTime_strictMono.monotone (show k+1 ≤ l by omega)
        omega
      exact sparseSpikeTime_strictMono.monotone hl
    · omega
  have hquiet : ∀ j, t+1 ≤ j → j < n+2 → unitLinearSpikeOffset j = 0 := by
    intro j hj hj'
    have h := hold j hj'
    unfold unitLinearSpikeOffset at h ⊢
    split_ifs at h ⊢ <;> omega
  obtain ⟨p, hp, hmass⟩ := exists_bit_nextAntidiagMass_le
    (unitLinearSpikeInput b) n (t+1) (t+1) (by omega) (by omega)
    (fun j hj ↦ by
      have ho := hold j (by omega)
      have hh := hb j
      unfold unitLinearSpikeInput
      omega)
    (fun j hj hj' ↦ by simpa [unitLinearSpikeInput, hquiet j hj (by omega)] using hb j)
  refine ⟨p, hp, ?_, hquiet (n+1) (by omega) (by omega), ?_⟩
  · exact ⟨k+1, by omega⟩
  · have hbudget : 2*((t+1+1)*(t+1)) + (n+1-(t+1)) ≤ 2*n := by
      have hsub : n+1-(t+1) = n-t := by omega
      rw [hsub]
      have hnsub : n-t+t = n := by omega
      nlinarith [sq_nonneg (t : ℤ)]
    change nextAntidiagMass (unitLinearSpikeInput b) n p ≤ n
    omega

theorem unitLinearSpikeInput_escape_of_opportunity (b : ℕ → ℕ) (n p : ℕ)
    (h : UnitLinearSpikeOpportunity b n p) (hp : b (n+1) = p) :
    2 ≤ diag (unitLinearSpikeInput b) (n+2) := by
  have hx : unitLinearSpikeInput b (n+1) = p := by
    simp [unitLinearSpikeInput, h.2.1, hp]
  have hm := h.2.2
  rw [← hx, nextAntidiagMass_actual] at hm
  have hs := self_le_diag_add_antidiag (unitLinearSpikeInput b) (n+1)
  change unitLinearSpikeInput b (n+2) ≤
    diag (unitLinearSpikeInput b) (n+2) + antidiag (unitLinearSpikeInput b) (n+1) at hs
  have ho : unitLinearSpikeOffset (n+2) = n+2 := by
    simp [unitLinearSpikeOffset, h.1]
  have hv : n+2 ≤ unitLinearSpikeInput b (n+2) := by simp [unitLinearSpikeInput, ho]
  omega

end LeanFormalizations.Gilbreath
