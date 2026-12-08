/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.CoveringSmooth235.Basic

/-!
# Davenport's covering satisfies the definitions (control)

Every modulus divides `12`, so covering `ℤ` reduces to covering the residues mod `12`.
-/

namespace LeanFormalizations.CoveringSmooth235

theorem davenport_residues :
    ∀ r : Fin 12, ∃ p ∈ davenport, ((r : ℕ) : ℤ) ≡ p.1 [ZMOD (p.2 : ℤ)] := by
  decide

theorem davenport_dvd_twelve : ∀ p ∈ davenport, p.2 ∣ 12 := by decide

theorem davenport_isSmoothCovering_proof : IsSmoothCovering 2 davenport := by
  refine ⟨⟨fun n => ?_, ?_, by decide⟩, ?_⟩
  · obtain ⟨p, hp, hr⟩ := davenport_residues ⟨(n % 12).toNat, by omega⟩
    refine ⟨p, hp, ?_⟩
    have h12 : n ≡ ((n % 12).toNat : ℤ) [ZMOD 12] := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      exact (Int.mod_modEq n 12).symm
    have hd : (p.2 : ℤ) ∣ 12 := by exact_mod_cast davenport_dvd_twelve p hp
    exact (h12.of_dvd hd).trans hr
  · intro x hx y hy h
    simp only [davenport, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · intro p hp
    simp only [davenport, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 1, 0, 0, by norm_num⟩
    · exact ⟨by norm_num, 2, 0, 0, by norm_num⟩
    · exact ⟨by norm_num, 0, 1, 0, by norm_num⟩
    · exact ⟨by norm_num, 1, 1, 0, by norm_num⟩
    · exact ⟨by norm_num, 2, 1, 0, by norm_num⟩

end LeanFormalizations.CoveringSmooth235
