/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.SparseSpikeEscape
import LeanFormalizations.Probability.Gilbreath.FiniteMean
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform

/-! # Independent adjacent-pair laws with a linear envelope and forced escapes -/
namespace LeanFormalizations.Gilbreath
open MeasureTheory ProbabilityTheory Filter
noncomputable section

/-- Fair law on the two-element type. -/
def fairBitLaw : Measure (Fin 2) := Measure.uniformOfFinset Finset.univ

instance fairBitLaw_probability : IsProbabilityMeasure fairBitLaw := by
  constructor
  norm_num [fairBitLaw, Measure.uniformOfFinset_apply, ENNReal.div_self]

/-- Countably many genuinely independent fair bits. -/
def fairBits : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ fairBitLaw)

instance fairBits_probability : IsProbabilityMeasure fairBits := by
  unfold fairBits
  infer_instance

theorem fairBits_coordinate (n : ℕ) (b : Fin 2) :
    fairBits.real {ω | ω n = b} = (1/2 : ℝ) := by
  have hm := Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairBitLaw) n
  have hs := congrArg (fun ν : Measure (Fin 2) ↦ ν {b}) hm
  rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton b)] at hs
  have he : fairBits {ω | ω n = b} = (2 : ENNReal)⁻¹ := by
    simpa [fairBits, fairBitLaw, Set.preimage, Set.mem_singleton_iff] using hs
  simp [measureReal_def, he]

/-- Each coordinate is fair on the adjacent pair determined by its sparse offset. -/
def sparseSpikeProcess (n : ℕ) (ω : ℕ → Fin 2) : ℕ :=
  sparseSpikeInput (fun j ↦ (ω j).val) n

theorem measurable_sparseSpikeProcess (n : ℕ) : Measurable (sparseSpikeProcess n) := by
  unfold sparseSpikeProcess sparseSpikeInput
  fun_prop

theorem sparseSpikeProcess_independent : iIndepFun sparseSpikeProcess fairBits := by
  exact iIndepFun_infinitePi (X := fun n (b : Fin 2) ↦ sparseSpikeOffset n + b.val)
    (fun _ ↦ measurable_of_countable _)

/-- The inputs satisfy the linear envelope at every index on every path. -/
theorem sparseSpikeProcess_le_linear (n : ℕ) (ω : ℕ → Fin 2) :
    sparseSpikeProcess n ω ≤ 2*(n+1) := by
  have h := sparseSpikeInput_le_linear (fun j ↦ (ω j).val)
    (fun j ↦ by have := (ω j).isLt; omega) n
  change sparseSpikeInput (fun j ↦ (ω j).val) n ≤ _
  omega

theorem sparseSpikeProcess_atom (n : ℕ) (b : Fin 2) :
    fairBits.real {ω | sparseSpikeProcess n ω = sparseSpikeOffset n + b.val} = 1/2 := by
  have he : {ω | sparseSpikeProcess n ω = sparseSpikeOffset n + b.val} =
      {ω | ω n = b} := by
    ext ω
    simp [sparseSpikeProcess, sparseSpikeInput, Fin.ext_iff]
  rw [he, fairBits_coordinate]

/-- CHT's nonconcentration condition holds uniformly, with the optimal gap 1/2. -/
theorem sparseSpikeProcess_twoSeparated (n : ℕ) (A : Set ℤ) (hA : TwoSeparated A) :
    fairBits.real {ω | (sparseSpikeProcess n ω : ℤ) ∈ A} ≤ (1/2 : ℝ) := by
  have h := prob_twoSeparated_le_of_adjacent fairBits (sparseSpikeProcess n)
    (measurable_sparseSpikeProcess n) (sparseSpikeOffset n) A hA
  have h₀ := sparseSpikeProcess_atom n (0 : Fin 2)
  have h₁ := sparseSpikeProcess_atom n (1 : Fin 2)
  norm_num at h₀ h₁
  rw [h₀, h₁] at h
  norm_num at h ⊢
  exact h

/-- Failure is pathwise, hence stronger than almost-sure failure. -/
theorem sparseSpikeProcess_frequently_escape (ω : ℕ → Fin 2) :
    ∃ᶠ n in atTop, diag (fun j ↦ sparseSpikeProcess j ω) n ∉ ({0,1} : Set ℕ) := by
  exact sparseSpikeInput_frequently_escape (fun j ↦ (ω j).val)
    (fun j ↦ by have := (ω j).isLt; omega)

/-- At depth two the antidiagonal and cumulative diagonal have disjoint ranges.
This is an exact negative control for extending i.i.d. reflection to merely
independent inputs. -/
theorem sparseSpikeProcess_reflection_bounds (ω : ℕ → Fin 2) :
    9 ≤ antidiag (fun j ↦ sparseSpikeProcess j ω) 2 ∧
      (∑ i ∈ Finset.range 3, diag (fun j ↦ sparseSpikeProcess j ω) i) ≤ 6 := by
  have ho : ∀ j, j < 2 → sparseSpikeOffset j = 0 := by
    intro j hj
    have h : j ∉ Set.range sparseSpikeTime := by
      rintro ⟨k, rfl⟩
      have := sparseSpikeTime_strictMono.monotone (Nat.zero_le k)
      change 2 ≤ sparseSpikeTime k at this
      omega
    simp [sparseSpikeOffset, h]
  have h₂ : sparseSpikeOffset 2 = 4 := sparseSpikeOffset_time 0
  have h₀' := (ω 0).isLt
  have h₁' := (ω 1).isLt
  have h₂' := (ω 2).isLt
  norm_num [antidiag, Finset.sum_range_succ, diag, row, sparseSpikeProcess,
    sparseSpikeInput, ho 0 (by omega), ho 1 (by omega), h₂, Nat.dist]
  omega

/-- Independence alone does not give the reflection identity in distribution. -/
theorem not_identDistrib_sparse_reflection :
    ¬IdentDistrib (fun ω ↦ antidiag (fun j ↦ sparseSpikeProcess j ω) 2)
      (fun ω ↦ ∑ i ∈ Finset.range 3, diag (fun j ↦ sparseSpikeProcess j ω) i)
      fairBits fairBits := by
  intro h
  have hm := h.measure_mem_eq (measurableSet_Ici (a := 9))
  have he₁ : {ω | antidiag (fun j ↦ sparseSpikeProcess j ω) 2 ∈ Set.Ici 9} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_univ, iff_true]
    exact (sparseSpikeProcess_reflection_bounds ω).1
  have he₂ : {ω | (∑ i ∈ Finset.range 3, diag (fun j ↦ sparseSpikeProcess j ω) i)
      ∈ Set.Ici 9} = ∅ := by
    ext ω
    have := (sparseSpikeProcess_reflection_bounds ω).2
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
    omega
  simp only [Set.preimage] at hm
  rw [he₁, he₂, measure_univ, measure_empty] at hm
  exact one_ne_zero hm

/-- Increasing the input cannot transfer a sparse-spike result to a uniform
envelope law: even a single diagonal entry is not monotone in the inputs. -/
theorem not_diag_monotone :
    ¬ (∀ a b : ℕ → ℕ, (∀ j, a j ≤ b j) → ∀ n, diag a n ≤ diag b n) := by
  intro h
  let a : ℕ → ℕ := fun j ↦ if j = 2 then 4 else 0
  let b : ℕ → ℕ := fun j ↦ if j = 1 then 2 else a j
  have hab : ∀ j, a j ≤ b j := by
    intro j
    by_cases hj : j = 1
    · subst j
      norm_num [a, b]
    · simp [b, hj]
  have hh := h a b hab 2
  norm_num [a, b, diag, row, Nat.dist] at hh

end
end LeanFormalizations.Gilbreath
