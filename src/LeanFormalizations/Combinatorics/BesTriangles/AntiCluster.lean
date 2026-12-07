/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.Conjectures

/-!
# Anti-oriented clusters: a barrier for the unoriented cluster method

Fang–Xu's lower bound (`Literature.FangXu.clusterLower`) bounds *every* `t`-unbalanced cluster.
Clusters whose unbalance runs against the cyclic order are cheaper than the Fang–Xu cluster.
So the unoriented route caps at `f ≥ 3t³ + O(t²)`, below the construction's `(1+√5)t³`.
Found 2026-10-06 by exact CP-SAT (`scripts/bes-triangles/cluster.py 2 2 3 4 --any`: optimum 12, proved).
-/

namespace LeanFormalizations.BesTriangles

open Tri

/-- The anti cluster at `t = 2`: parts of sizes `2, 3, 4`.  `V₀` and `V₁` are complete, `V₁` and
`V₂` are complete, and `V₀`-vertex `i` sees the two `V₂`-vertices of the other half. -/
def anti234 : Tri 2 3 4 where
  e01 _ _ := true
  e12 _ _ := true
  e20 k i := decide (i.val = if k.val < 2 then 1 else 0)

theorem anti234_isCluster : anti234.IsCluster 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem anti234_triangles : anti234.triangles = 12 := by decide

/-- **The unoriented cluster conjecture is false**: `anti234` is `2`-unbalanced (`4 − 2 = 2`) with
12 triangles, below `fxMin 2 = 15`. -/
theorem not_clusterConjectureAny : ¬ ClusterConjectureAny := by
  intro h
  have := h 2 2 3 4 anti234 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold Unbalanced; decide) anti234_isCluster
  rw [anti234_triangles, fxMin_small.2.1] at this
  omega

/-- **Anti family.**  For `t ≤ y ≤ 2t` there is a cluster with sizes
`(t, y, 2t)`.  It is `t`-unbalanced against the cyclic order, and has `y · max(t², 2t(2t−y))`
triangles.  Construction: `V₀–V₁` and `V₁–V₂` complete; `V₀–V₂` has every `V₀`-vertex of degree
`t`, spread so that each `V₂`-vertex gets at least `2t − y`.  That needs `2t(2t−y) ≤ t·(V₀–V₂ edges)`
and is arranged by a circulant.  Then `τ = y · e(V₀,V₂)`.  At `y = ⌈3t/2⌉` this is
`(3/2)t³ + O(t²)`, below `fxMin t = φt³ + O(t²)`.  `anti234` is the case `t = 2, y = 3`. -/
theorem anti_family (t y : ℕ) (ht : 0 < t) (hy : t ≤ y) (hy' : y ≤ 2 * t) :
    ∃ G : Tri t y (2 * t), G.IsCluster t ∧ Unbalanced t t y (2 * t) ∧
      G.triangles = y * max (t ^ 2) (2 * t * (2 * t - y)) := by
  sorry

end LeanFormalizations.BesTriangles
