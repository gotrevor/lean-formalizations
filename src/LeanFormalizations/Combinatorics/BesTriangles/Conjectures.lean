/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.Basic

/-!
# Literature inputs, the gluing reduction, and the exactness conjecture

Literature results enter as cited `Prop`s.  New statements that are not yet proved in Lean carry
an English proof or the evidence for them.
-/

namespace LeanFormalizations.BesTriangles

open Tri

/-- **Fang–Xu 2026, Theorem 4.1** (arXiv:2609.20590): a `t`-unbalanced cyclic cluster with nonempty
parts has at least `6t³/5` triangles. -/
def Literature.FangXu.clusterLower : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → 0 < a → 0 < b → 0 < c →
    Unbalanced t a b c → G.IsCluster t → 6 * t ^ 3 ≤ 5 * G.triangles

/-- **Fang–Xu 2026, §2 construction**: for `t ≤ p ≤ 2t` and `n ≥ 2p + 3t` there is a balanced
tripartite graph with minimum degree `n + t` and exactly `2 p · max(t², (p+t)(2t−p))` triangles.
(Transcribed and counted directly for small cases in `scripts/bes-triangles/graphs.py`.) -/
def Literature.FangXu.construction : Prop :=
  ∀ t p n : ℕ, 1 ≤ t → t ≤ p → p ≤ 2 * t → 2 * p + 3 * t ≤ n →
    ∃ G : Tri n n n, G.MinDegGe (n + t) ∧ G.triangles = 2 * fxCluster t p

/-- **Gluing (believed).**  Any cluster oriented as the gluing needs
yields, for all large `n`, a balanced graph with minimum degree `n + t` and exactly twice its
triangles.

English proof.  Rotate so that `|V₁| ≥ |V₀| + t`.  Take two copies `H, H'` of the cluster and put
copy `H` on (A_b, B_c, C_a) := (V₀, V₁, V₂) and copy `H'` on (A_c, C_b, B_a) := (V₀, V₁, V₂).  Add
big classes `A*, B*, C*` filling each part to size `n`, with `A*` complete to `B*` and `C*`,
`B* ≁ C*`.  Small-to-big incidences: `A_b ~ B*`, `A_c ~ C*`, `B_c ~ C*`, `B_a ~ A*`, `C_a ~ A*`,
`C_b ~ B*`.  Between copies: `A_b ~ B_a`, `B_c ~ C_b`, `C_a ~ A_c` complete; `B_a ≁ C_a`,
`A_b ≁ C_b`, `A_c ≁ B_c`.  No triangle meets a big class, and the cross edges close no triangle,
so the triangles are those of `H` and `H'`.  Degrees: each small vertex gets `n − s_X` from its big
class, and the cluster condition plus the complete cross edges supply the remaining `s_X + t`.
`B*` needs `|C_b| ≥ |A_c| + t` and `C*` needs `|B_c| ≥ |A_b| + t`; both are the orientation
hypothesis.  Checked by machine at the reduced level (`scripts/bes-triangles/reduced.py`, `pattern.py`), not yet
on an explicit blow-up. -/
theorem glue (t a b c : ℕ) (H : Tri a b c) (ht : 0 < t) (hdir : a + t ≤ b) (hH : H.IsCluster t) :
    ∃ n₀, ∀ n ≥ n₀, ∃ G : Tri n n n, G.MinDegGe (n + t) ∧ G.triangles = 2 * H.triangles := by
  sorry

/-- **Cluster conjecture.**  Every oriented `t`-unbalanced cluster has at
least as many triangles as the best Fang–Xu cluster.

Evidence: CP-SAT proves `min = fxCluster t x` at every size cell tried near `x ∈ [t, 2t]`, for
`t = 2, 3, 4` (`runs/cluster_t3.jsonl`, `runs/cluster_t4.jsonl`).  A full `t = 2` scan of all
cells with sizes ≤ 9 found nothing below `15 = fxMin 2`, although large cells were not proved
optimal.  The per-cell formula fails off that range (the `t = 2` cell `(5, 7, 5)` reaches 15), so
the claim is about the global minimum.  The hand case: if `V₀` is complete to `V₁ ∪ V₂`, then
`τ = |V₀| · e(V₁,V₂) ≥ |V₀| · max(|V₂| t, (|V₀|+t)(|V₂|+t−|V₀|))`. -/
def ClusterConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → DirUnbalanced t a b c → G.IsCluster t →
    fxMin t ≤ G.triangles

/-- The same with Fang–Xu's unoriented unbalance (what their partition lemma produces). -/
def ClusterConjectureAny : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → 0 < a → 0 < b → 0 < c → Unbalanced t a b c →
    G.IsCluster t → fxMin t ≤ G.triangles

/-- **Exactness conjecture.**  For each `t`, once `n` is large, `f(n,t) = 2 · fxMin t`: the
Fang–Xu construction is optimal.  Upper half is `Literature.FangXu.construction`; the lower half
follows from Fang–Xu's partition lemma (Lemma 3.2) plus `ClusterConjectureAny`. -/
def BESExact : Prop :=
  ∀ t : ℕ, 0 < t → ∃ n₀, ∀ n ≥ n₀, ∀ G : Tri n n n, G.MinDegGe (n + t) → 2 * fxMin t ≤ G.triangles

end LeanFormalizations.BesTriangles
