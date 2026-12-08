/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Sparse spikes on an arbitrary binary background

The mechanism is deterministic and uses neither stationarity nor reflection.
A binary suffix bounds all but a fixed number of antidiagonal entries by one.
A sufficiently late spike of height twice its index therefore forces escape.
-/

namespace LeanFormalizations.Gilbreath
open Finset Filter
open scoped Classical

/-- Local version of the maximum principle, on precisely the dependence cone. -/
theorem row_le_of_interval (a : ℕ → ℕ) (M i j : ℕ)
    (h : ∀ l, j ≤ l → l ≤ j + i → a l ≤ M) : row a i j ≤ M := by
  induction i generalizing j with
  | zero => exact h j le_rfl (by omega)
  | succ i ih =>
    have h₁ := ih j (fun l hl hu ↦ h l hl (by omega))
    have h₂ := ih (j+1) (fun l hl hu ↦ h l (by omega) (by omega))
    simp only [row_succ, Nat.dist]
    omega

/-- A prefix of length `m` bounded by `M`, followed by binary inputs, costs
at most `m*M + (n+1)` in antidiagonal mass, regardless of earlier escapes. -/
theorem antidiag_le_of_binary_suffix (a : ℕ → ℕ) (n m M : ℕ)
    (hm : m ≤ n+1) (hM : ∀ j, j ≤ n → a j ≤ M)
    (hb : ∀ j, m ≤ j → j ≤ n → a j ≤ 1) :
    antidiag a n ≤ m*M + (n+1) := by
  have hrefl : antidiag a n = ∑ j ∈ range (n+1), row a (n-j) j := by
    rw [antidiag, ← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1 <;> omega
  rw [hrefl, show n+1 = m+(n+1-m) by omega, sum_range_add]
  have h₁ : ∑ j ∈ range m, row a (n-j) j ≤ m*M := by
    calc
      _ ≤ ∑ _j ∈ range m, M := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact row_le_of_interval a M _ _ (fun l _ hl ↦ hM l (by omega))
      _ = _ := by simp
  have h₂ : ∑ j ∈ range (n+1-m), row a (n-(m+j)) (m+j) ≤ n+1-m := by
    calc
      _ ≤ ∑ _j ∈ range (n+1-m), 1 := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact row_le_of_interval a 1 _ _ (fun l hl hu ↦ hb l (by omega) (by omega))
      _ = _ := by simp
  omega

/-- Arrival criterion after a binary gap. -/
theorem diag_ge_two_of_sparse_spike (a : ℕ → ℕ) (n m M : ℕ)
    (hn : 0 < n) (hm : m ≤ n) (hM : ∀ j, j < n → a j ≤ M)
    (hb : ∀ j, m ≤ j → j < n → a j ≤ 1)
    (hgap : m*M+2 ≤ n) (hspike : 2*n ≤ a n) : 2 ≤ diag a n := by
  have hS := antidiag_le_of_binary_suffix a (n-1) m M (by omega)
    (fun j hj ↦ hM j (by omega)) (fun j hj hk ↦ hb j hj (by omega))
  have hs := self_le_diag_add_antidiag a (n-1)
  rw [show n-1+1 = n by omega] at hs
  omega

/-- Deterministic spike schedule: 2, 36, 5476, ... . -/
def sparseSpikeTime : ℕ → ℕ
  | 0 => 2
  | k+1 => 4*(sparseSpikeTime k+1)^2

/-- Strict separation of the spike times. -/
theorem sparseSpikeTime_strictMono : StrictMono sparseSpikeTime := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [sparseSpikeTime]
  nlinarith [sq_nonneg (sparseSpikeTime k : ℤ)]

/-- Offset at spike times; zero at every other coordinate. -/
noncomputable def sparseSpikeOffset (n : ℕ) : ℕ :=
  if n ∈ Set.range sparseSpikeTime then 2*n else 0

/-- Add a deterministic sparse offset to the binary noise. -/
noncomputable def sparseSpikeInput (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  sparseSpikeOffset n + b n

@[simp] theorem sparseSpikeOffset_time (k : ℕ) :
    sparseSpikeOffset (sparseSpikeTime k) = 2*sparseSpikeTime k := by
  simp [sparseSpikeOffset]

theorem sparseSpikeInput_le_linear (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 1) (n : ℕ) :
    sparseSpikeInput b n ≤ 2*n+1 := by
  have := hb n
  unfold sparseSpikeInput sparseSpikeOffset
  split_ifs <;> omega

/-- Every spike escapes, for every possible binary background. -/
theorem sparseSpikeInput_escape (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 1) (k : ℕ) :
    2 ≤ diag (sparseSpikeInput b) (sparseSpikeTime k) := by
  have hmono := sparseSpikeTime_strictMono
  have hmin : ∀ k, 2 ≤ sparseSpikeTime k := fun k ↦ hmono.monotone (Nat.zero_le k)
  have hoff : ∀ j, j < 2 → sparseSpikeOffset j = 0 := by
    intro j hj
    have : j ∉ Set.range sparseSpikeTime := by
      rintro ⟨l, rfl⟩
      have := hmin l
      omega
    simp [sparseSpikeOffset, this]
  cases k with
  | zero =>
    apply diag_ge_two_of_sparse_spike (sparseSpikeInput b) 2 0 1
    · omega
    · omega
    · intro j hj
      simpa [sparseSpikeInput, hoff j hj] using hb j
    · intro j _ hj
      simpa [sparseSpikeInput, hoff j hj] using hb j
    · omega
    · change 2*sparseSpikeTime 0 ≤ sparseSpikeInput b (sparseSpikeTime 0)
      simp [sparseSpikeInput]
  | succ k =>
    let p := sparseSpikeTime k
    let n := sparseSpikeTime (k+1)
    have hn : n = 4*(p+1)^2 := rfl
    have hpn : p < n := hmono (Nat.lt_succ_self k)
    have hp : 2 ≤ p := hmin k
    have hold : ∀ j, j < n → sparseSpikeOffset j ≤ 2*p := by
      intro j hj
      unfold sparseSpikeOffset
      split_ifs with h
      · obtain ⟨l, rfl⟩ := h
        have hl : l ≤ k := by
          by_contra hh
          have := hmono.monotone (show k+1 ≤ l by omega)
          omega
        have := hmono.monotone hl
        omega
      · omega
    have hquiet : ∀ j, p+1 ≤ j → j < n → sparseSpikeOffset j = 0 := by
      intro j hj hj'
      have h := hold j hj'
      unfold sparseSpikeOffset at h ⊢
      split_ifs at h ⊢ <;> omega
    apply diag_ge_two_of_sparse_spike (sparseSpikeInput b) n (p+1) (2*p+1)
    · omega
    · omega
    · intro j hj
      have := hold j hj
      have := hb j
      unfold sparseSpikeInput
      omega
    · intro j hj hj'
      simpa [sparseSpikeInput, hquiet j hj hj'] using hb j
    · rw [hn]
      nlinarith
    · dsimp [n]
      simp [sparseSpikeInput]

/-- The sparse schedule produces arbitrarily late escapes, pathwise. -/
theorem sparseSpikeInput_frequently_escape (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 1) :
    ∃ᶠ n in atTop, diag (sparseSpikeInput b) n ∉ ({0,1} : Set ℕ) := by
  rw [frequently_atTop]
  intro N
  refine ⟨sparseSpikeTime N, ?_, ?_⟩
  · exact sparseSpikeTime_strictMono.id_le N
  · have := sparseSpikeInput_escape b hb N
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end LeanFormalizations.Gilbreath
