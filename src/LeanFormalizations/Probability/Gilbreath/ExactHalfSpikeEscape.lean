/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.BinaryAntidiag
import LeanFormalizations.Probability.Gilbreath.SparseSpikeEscape

/-! # Exact-half spikes after favorable fresh binary blocks

The fresh antidiagonal segment is charged at its actual mass. All remaining
entries are charged to the bounded old prefix. A lower-tail block therefore
forces an escape at a spike of height exactly `floor(n/2)`.
-/

namespace LeanFormalizations.Gilbreath
open Finset Filter
open scoped Classical

/-- Keep the actual fresh-segment mass rather than its worst-case length. -/
theorem antidiag_le_fresh_mass_add_prefix (a : ℕ → ℕ) (m L M : ℕ)
    (hn : 0 < m+L) (hM : ∀ j < m+L, a j ≤ M) :
    antidiag a (m+L-1) ≤
      (∑ i ∈ range L, antidiagState a (m+L-1) i) + m*M := by
  unfold antidiag
  rw [show m+L-1+1 = L+m by omega, sum_range_add]
  apply Nat.add_le_add_left
  calc
    (∑ i ∈ range m, row a (L+i) (m+L-1-(L+i))) ≤ ∑ _i ∈ range m, M := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact row_le_of_interval a M _ _ (fun j _ hj ↦ hM j (by omega))
    _ = m*M := by simp

/-- A fresh binary antidiagonal with deficit `m*M+2` pays for every old entry
and forces the following exact-half spike to escape. -/
theorem diag_ge_two_of_fresh_half_mass (a : ℕ → ℕ) (m L M : ℕ)
    (hn : 0 < m+L) (hM : ∀ j < m+L, a j ≤ M)
    (hmass : 2*((∑ i ∈ range L, antidiagState a (m+L-1) i) + m*M+2) ≤ L)
    (hspike : (m+L)/2 ≤ a (m+L)) : 2 ≤ diag a (m+L) := by
  have hS := antidiag_le_fresh_mass_add_prefix a m L M hn hM
  have hs := self_le_diag_add_antidiag a (m+L-1)
  rw [show m+L-1+1 = m+L by omega] at hs
  omega

/-- The gap is long enough for a fixed positive-probability lower tail at the
entire deterministic old-prefix budget. -/
def exactHalfSpikeTime : ℕ → ℕ
  | 0 => 2
  | k+1 => exactHalfSpikeTime k + 1 + 8*((exactHalfSpikeTime k+1)^2+2)^2

theorem exactHalfSpikeTime_strictMono : StrictMono exactHalfSpikeTime := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [exactHalfSpikeTime]
  omega

def exactHalfBlockLength (k : ℕ) : ℕ := 8*((exactHalfSpikeTime k+1)^2+2)^2

@[simp] theorem exactHalfSpikeTime_succ (k : ℕ) :
    exactHalfSpikeTime (k+1) = exactHalfSpikeTime k+1+exactHalfBlockLength k := rfl

noncomputable def exactHalfSpikeOffset (n : ℕ) : ℕ :=
  if n ∈ Set.range exactHalfSpikeTime then n/2 else 0

noncomputable def exactHalfSpikeInput (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  exactHalfSpikeOffset n + b n

@[simp] theorem exactHalfSpikeOffset_time (k : ℕ) :
    exactHalfSpikeOffset (exactHalfSpikeTime k) = exactHalfSpikeTime k/2 := by
  simp [exactHalfSpikeOffset]

theorem exactHalfSpikeInput_le (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) (n : ℕ) :
    exactHalfSpikeInput b n ≤ n/2+1 := by
  have := hb n
  unfold exactHalfSpikeInput exactHalfSpikeOffset
  split_ifs <;> omega

theorem exactHalfSpikeOffset_before (k j : ℕ) (hj : j < exactHalfSpikeTime (k+1)) :
    exactHalfSpikeOffset j ≤ exactHalfSpikeTime k := by
  unfold exactHalfSpikeOffset
  split_ifs with h
  · obtain ⟨l, rfl⟩ := h
    have hl : l ≤ k := by
      by_contra hh
      have := exactHalfSpikeTime_strictMono.monotone (show k+1 ≤ l by omega)
      omega
    have := exactHalfSpikeTime_strictMono.monotone hl
    omega
  · omega

theorem exactHalfSpikeOffset_gap (k j : ℕ)
    (hj : exactHalfSpikeTime k < j) (hj' : j < exactHalfSpikeTime (k+1)) :
    exactHalfSpikeOffset j = 0 := by
  unfold exactHalfSpikeOffset
  split_ifs with h
  · obtain ⟨l, rfl⟩ := h
    by_cases hl : l ≤ k
    · have := exactHalfSpikeTime_strictMono.monotone hl
      omega
    · have := exactHalfSpikeTime_strictMono.monotone (show k+1 ≤ l by omega)
      omega
  · rfl

/-- Transform a forward-ordered input block into its antidiagonal. Reversal
and the triangular binary transform are both equivalences. -/
def forwardBinaryAntidiagEquiv (L : ℕ) : (Fin L → Fin 2) ≃ (Fin L → Fin 2) :=
  ({ toFun := fun b i ↦ b i.rev
     invFun := fun b i ↦ b i.rev
     left_inv := fun b ↦ by funext i; simp
     right_inv := fun b ↦ by funext i; simp } :
    (Fin L → Fin 2) ≃ (Fin L → Fin 2)).trans (binaryAntidiagEquiv L)

@[simp] theorem forwardBinaryAntidiagEquiv_apply (L : ℕ) (b : Fin L → Fin 2) :
    forwardBinaryAntidiagEquiv L b = binaryAntidiagEquiv L (fun i ↦ b i.rev) := rfl

/-- All fresh input blocks with sufficient transformed-mass deficit. -/
noncomputable def halfMassWords (B L : ℕ) : Finset (Fin L → Fin 2) :=
  Finset.univ.filter (fun b ↦ 2*((∑ i, (forwardBinaryAntidiagEquiv L b i).val)+B) ≤ L)

theorem halfMassWords_card (B L : ℕ) (hL : 8*B^2 ≤ L) :
    2^L ≤ 24*(halfMassWords B L).card := by
  let e : {b : Fin L → Fin 2 //
      2*((∑ i, (forwardBinaryAntidiagEquiv L b i).val)+B) ≤ L} ≃
      {b : Fin L → Fin 2 // 2*((∑ i, (b i).val)+B) ≤ L} :=
    (forwardBinaryAntidiagEquiv L).subtypeEquiv (fun _ ↦ Iff.rfl)
  have hc : (halfMassWords B L).card =
      Fintype.card {b : Fin L → Fin 2 // 2*((∑ i, (b i).val)+B) ≤ L} := by
    rw [← Fintype.card_congr e, Fintype.card_subtype]
    rfl
  rw [hc]
  exact uniformBinaryLowerTail_card B L hL

/-- The finite favorable family, read from the actual gap bits, forces escape
for every old history and for either atom of the following spike. -/
theorem exactHalfSpikeInput_escape_of_block (b : ℕ → Fin 2) (k : ℕ)
    (hgood : (fun i : Fin (exactHalfBlockLength k) ↦ b (exactHalfSpikeTime k+1+i.val)) ∈
      halfMassWords ((exactHalfSpikeTime k+1)^2+2) (exactHalfBlockLength k)) :
    2 ≤ diag (exactHalfSpikeInput (fun j ↦ (b j).val)) (exactHalfSpikeTime (k+1)) := by
  let m := exactHalfSpikeTime k+1
  let L := exactHalfBlockLength k
  let a := exactHalfSpikeInput (fun j ↦ (b j).val)
  have ht : exactHalfSpikeTime (k+1) = m+L := exactHalfSpikeTime_succ k
  have hbits : ∀ j, m ≤ j → j < m+L → a j < 2 := by
    intro j hj hj'
    have ho := exactHalfSpikeOffset_gap k j (by omega) (by omega)
    simpa [a, exactHalfSpikeInput, ho] using (b j).isLt
  have hreverse : reverseIntervalBits a m L hbits =
      fun i : Fin L ↦ b (m+i.rev.val) := by
    funext i
    apply Fin.ext
    have ho := exactHalfSpikeOffset_gap k (m+L-1-i.val) (by omega) (by omega)
    simp only [reverseIntervalBits, a, exactHalfSpikeInput, ho, Nat.zero_add]
    congr 2
    simp only [Fin.val_rev]
    omega
  have heq : (∑ i, (forwardBinaryAntidiagEquiv L (fun i : Fin L ↦ b (m+i.val)) i).val) =
      ∑ i ∈ range L, antidiagState a (m+L-1) i := by
    rw [forwardBinaryAntidiagEquiv_apply, ← hreverse]
    simp_rw [binaryAntidiagEquiv_reverseIntervalBits a m L hbits]
    exact Fin.sum_univ_eq_sum_range _ L
  have hmass : 2*((∑ i ∈ range L, antidiagState a (m+L-1) i)+m*m+2) ≤ L := by
    have hg := (Finset.mem_filter.mp hgood).2
    change 2*((∑ i, (forwardBinaryAntidiagEquiv L (fun i : Fin L ↦ b (m+i.val)) i).val)
      +(m^2+2)) ≤ L at hg
    rw [heq] at hg
    simpa [pow_two, Nat.add_assoc] using hg
  rw [ht]
  refine diag_ge_two_of_fresh_half_mass a m L m (by dsimp [m]; omega) ?_ hmass ?_
  · intro j hj
    have ho := exactHalfSpikeOffset_before k j (by omega)
    have hb := (b j).isLt
    dsimp [a, exactHalfSpikeInput, m]
    omega
  · rw [← ht]
    simp only [a, exactHalfSpikeInput, exactHalfSpikeOffset_time]
    omega

end LeanFormalizations.Gilbreath
