/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.AntiCluster

/-!
# Exact reduction: `f(n,t) = 2 · c_dir(t)` for all large `n`

`c_dir(t)` is the least number of triangles in a cluster oriented as `|V₁| ≥ |V₀| + t`.  The upper
half is `glue` (two copies, explicit; checked by direct counting in `scripts/bes-triangles/tests/test_bes.py`).  The lower
half is `dir_split`, a sharpening of Fang–Xu's partition lemma (arXiv:2609.20590, Lemma 3.2) from
"`t`-unbalanced" to "oriented-unbalanced".  `anti234` shows the orientation is the whole point: the
unoriented cluster minimum is strictly smaller at `t = 2`.
-/

namespace LeanFormalizations.BesTriangles

open Tri

/-- Triangle counts achieved by oriented clusters (`|V₁| ≥ |V₀| + t`). -/
def dirCosts (t : ℕ) : Set ℕ :=
  {m | ∃ (a b c : ℕ) (H : Tri a b c), a + t ≤ b ∧ H.IsCluster t ∧ H.triangles = m}

/-- `c_dir(t)`: the least triangle count of an oriented cluster. -/
noncomputable def cDir (t : ℕ) : ℕ := sInf (dirCosts t)

/-- The complete cluster on sizes `(t, 2t, 2t)` is oriented, so `dirCosts t` is nonempty. -/
def completeTri (a b c : ℕ) : Tri a b c := ⟨fun _ _ => true, fun _ _ => true, fun _ _ => true⟩

theorem completeTri_isCluster (t : ℕ) : (completeTri t (2 * t) (2 * t)).IsCluster t := by
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩ <;>
    simp [completeTri, Tri.deg0, Tri.deg1, Tri.deg2] <;> omega

theorem dirCosts_nonempty (t : ℕ) : (dirCosts t).Nonempty :=
  ⟨_, t, 2 * t, 2 * t, completeTri t (2 * t) (2 * t), by omega, completeTri_isCluster t, rfl⟩

/-- **Oriented split.**  If `G` is balanced with minimum degree `n + t` and
`n > 3τ² + 2τ − 2`, then `G` contains two vertex-disjoint oriented clusters whose triangle counts
add up to at most `τ(G)`.

English proof.  Follow Fang–Xu's Lemma 3.2, replacing "no initial segment is `t`-unbalanced" by
"no initial segment `R` has `|R∩V_{j+1}| − |R∩V_j| ≥ t` for any `j`".  The three cyclic
differences sum to zero, so every pairwise difference is then `≤ 2t − 2`.  Claim 2 uses only a
difference of the form `|R∩V_{i−1}| − |R∩V_{i+1}| = |R∩V_{(i+1)+1}| − |R∩V_{i+1}|` and survives
verbatim.  Claim 4's bound becomes `(2t−2) + 3τ(D_r) − 2t = 3τ(D_r) − 2`, exactly the stated
bound.  Claims 3 and 5 are unchanged.  So an oriented initial segment `S` exists, and Claim 1 turns
it into `G₁ = G[S]` (forward) and `G₂ = G[Sᶜ]` (reverse order).  With `|V²ᵢ| = n − |V¹ᵢ|`, an
oriented `G₁` makes `G₂` oriented in its reversed order.  Rotate each so that `|V₁| ≥ |V₀| + t`. -/
theorem dir_split (t n : ℕ) (ht : 0 < t) (G : Tri n n n) (hG : G.MinDegGe (n + t))
    (hn : 3 * G.triangles ^ 2 + 2 * G.triangles < n + 2) :
    ∃ m₁ ∈ dirCosts t, ∃ m₂ ∈ dirCosts t, m₁ + m₂ ≤ G.triangles := by
  sorry

/-- **Exact reduction.**  For every `t ≥ 1`, once `n` is large,
`f(n,t) = 2 · c_dir(t)`: the minimum is attained, and nothing goes below it.  Proved here from
`glue` and `dir_split`. -/
theorem bes_eq_two_cDir (t : ℕ) (ht : 0 < t) :
    ∃ n₀, ∀ n ≥ n₀,
      (∃ G : Tri n n n, G.MinDegGe (n + t) ∧ G.triangles = 2 * cDir t) ∧
      ∀ G : Tri n n n, G.MinDegGe (n + t) → 2 * cDir t ≤ G.triangles := by
  obtain ⟨a, b, c, H, hab, hH, hτ⟩ := Nat.sInf_mem (dirCosts_nonempty t)
  obtain ⟨n₁, hn₁⟩ := glue t a b c H ht hab hH
  refine ⟨max n₁ (12 * cDir t ^ 2 + 4 * cDir t + 1), fun n hn => ⟨?_, fun G hG => ?_⟩⟩
  · obtain ⟨G, hG, hGτ⟩ := hn₁ n (le_of_max_le_left hn)
    exact ⟨G, hG, by rw [hGτ, hτ]; rfl⟩
  · by_contra hlt
    push_neg at hlt
    have hbig : 12 * cDir t ^ 2 + 4 * cDir t + 1 ≤ n := le_of_max_le_right hn
    have hsmall : 3 * G.triangles ^ 2 + 2 * G.triangles < n + 2 := by nlinarith
    obtain ⟨m₁, h₁, m₂, h₂, hsum⟩ := dir_split t n ht G hG hsmall
    have := Nat.sInf_le h₁
    have := Nat.sInf_le h₂
    unfold cDir at hlt
    omega

/-- The exactness conjecture is now equivalent to the oriented cluster conjecture at the level of
the minimum: `c_dir(t) = fxMin t`.  (`≤` is the Fang–Xu cluster; `≥` is open.) -/
def CDirEqFx : Prop := ∀ t, 0 < t → fxMin t ≤ cDir t

end LeanFormalizations.BesTriangles
