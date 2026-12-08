/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.ExactHalfSpikeEscape
import LeanFormalizations.Probability.Gilbreath.FairBitWordTrials

/-! # Independent recurrent escapes under the exact half-linear envelope

The inputs are fair adjacent pairs, with offset `floor(n/2)` at sparse
deterministic times and zero elsewhere. A positive fraction of every fresh
gap's bit words force the following spike to escape, regardless of the past.
-/

namespace LeanFormalizations.Gilbreath
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def exactHalfSpikeProcess (n : ℕ) (ω : ℕ → Fin 2) : ℕ :=
  exactHalfSpikeInput (fun j ↦ (ω j).val) n

theorem measurable_exactHalfSpikeProcess (n : ℕ) :
    Measurable (exactHalfSpikeProcess n) := by
  unfold exactHalfSpikeProcess exactHalfSpikeInput
  fun_prop

theorem exactHalfSpikeProcess_independent : iIndepFun exactHalfSpikeProcess fairBits :=
  iIndepFun_infinitePi (X := fun n (b : Fin 2) ↦ exactHalfSpikeOffset n + b.val)
    (fun _ ↦ measurable_of_countable _)

theorem exactHalfSpikeProcess_le (n : ℕ) (ω : ℕ → Fin 2) :
    exactHalfSpikeProcess n ω ≤ n/2+1 :=
  exactHalfSpikeInput_le (fun j ↦ (ω j).val)
    (fun j ↦ by have := (ω j).isLt; omega) n

theorem exactHalfSpikeProcess_atom (n : ℕ) (b : Fin 2) :
    fairBits.real {ω | exactHalfSpikeProcess n ω = exactHalfSpikeOffset n+b.val} = 1/2 := by
  have he : {ω | exactHalfSpikeProcess n ω = exactHalfSpikeOffset n+b.val} =
      {ω | ω n = b} := by
    ext ω
    simp [exactHalfSpikeProcess, exactHalfSpikeInput, Fin.ext_iff]
  rw [he, fairBits_coordinate]

theorem exactHalfSpikeProcess_twoSeparated (n : ℕ) (A : Set ℤ) (hA : TwoSeparated A) :
    fairBits.real {ω | (exactHalfSpikeProcess n ω : ℤ) ∈ A} ≤ (1/2 : ℝ) := by
  have h := prob_twoSeparated_le_of_adjacent fairBits (exactHalfSpikeProcess n)
    (measurable_exactHalfSpikeProcess n) (exactHalfSpikeOffset n) A hA
  have h₀ := exactHalfSpikeProcess_atom n (0 : Fin 2)
  have h₁ := exactHalfSpikeProcess_atom n (1 : Fin 2)
  norm_num at h₀ h₁
  rw [h₀, h₁] at h
  norm_num at h ⊢
  exact h

/-- Every favorable fresh-block family has probability at least `1/24`.
Disjoint word-family recurrence is applied to fair bits, and the deterministic
spike lemma transfers each success to an escape of the non-identical process. -/
theorem exactHalfSpikeProcess_ae_frequently_escape :
    ∀ᵐ ω ∂fairBits, ∃ᶠ n in atTop,
      diag (fun j ↦ exactHalfSpikeProcess j ω) n ∉ ({0,1} : Set ℕ) := by
  let W := fun k ↦ halfMassWords ((exactHalfSpikeTime k+1)^2+2) (exactHalfBlockLength k)
  have hgap (k : ℕ) : exactHalfSpikeTime k + exactHalfBlockLength k ≤
      exactHalfSpikeTime (k+1) := by rw [exactHalfSpikeTime_succ]; omega
  have hcard (k : ℕ) : (1/24 : ℝ)*(2 : ℝ)^(exactHalfBlockLength k) ≤ (W k).card := by
    have h := halfMassWords_card ((exactHalfSpikeTime k+1)^2+2) (exactHalfBlockLength k)
      (by rfl)
    have hR : (2 : ℝ)^(exactHalfBlockLength k) ≤ 24*((W k).card : ℝ) := by
      exact_mod_cast h
    linarith
  filter_upwards [ae_frequently_fairBitWord_family exactHalfSpikeTime
    exactHalfSpikeTime_strictMono.monotone exactHalfBlockLength W hgap
    (1/24) (by norm_num) hcard] with ω hω
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k, hk, hgood⟩ := frequently_atTop.mp hω N
  refine ⟨exactHalfSpikeTime (k+1), ?_, ?_⟩
  · exact hk.trans ((Nat.le_succ k).trans (exactHalfSpikeTime_strictMono.id_le (k+1)))
  · have h := exactHalfSpikeInput_escape_of_block ω k hgood
    change 2 ≤ diag (fun j ↦ exactHalfSpikeProcess j ω) (exactHalfSpikeTime (k+1)) at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end
end LeanFormalizations.Gilbreath
