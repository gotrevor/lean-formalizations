/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.Reduction

/-!
# Universal parts, arc loads, and the asymptotic cluster conjectures

Every extremal cluster found so far, in both orientations, is a *universal-part* cluster up to
rotation and dead padding: one part complete to the other two on the triangle-carrying vertices.
The Fang–Xu cluster has `V₀` universal (`φt³`); the anti family has `V₁` universal (`(3/2)t³`).
`universal_lower` is the hand bound for that case, and `universal_dir_ge_fxMin` shows it already
gives `fxMin` once the cluster is oriented.  What is missing for `CDirEqFx` is a reduction of an
arbitrary cluster to this case.

Evidence for the asymptotic conjectures (2026-10-06, `scripts/bes-triangles/continuous.py`): a k-class
graphon search, where each part splits into `k` weighted classes with quasi-random densities between
classes.  Every feasible point is an asymptotic construction.  With dir (`|V₁| ≥ |V₀| + t`), the
minimum is `φ = 1.6180339…` for `k = 1, 2, 3, 4` (500 to 2400 SLSQP starts each,
`runs/cont_k{3,4}_dir.jsonl`).  With anti (`|V₀| ≥ |V₁| + t`), the minimum is `3/2` for
`k = 1, 2, 3`.  Optima found are rotations of the Fang–Xu (resp. anti) live part padded with
triangle-free classes.
-/

namespace LeanFormalizations.BesTriangles

open Tri

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- `V₀` is complete to `V₁` and to `V₂`. -/
def UniversalV0 : Prop := (∀ i j, G.e01 i j = true) ∧ (∀ k i, G.e20 k i = true)

/-- Out-degrees in the cyclic orientation `V₀ → V₁ → V₂ → V₀`. -/
def out0 (i : Fin a) : ℕ := (Finset.univ.filter fun j => G.e01 i j).card
def out1 (j : Fin b) : ℕ := (Finset.univ.filter fun k => G.e12 j k).card
def out2 (k : Fin c) : ℕ := (Finset.univ.filter fun i => G.e20 k i).card

/-- Triangles through the `V₀V₁` edge `ij` (its common neighbours in `V₂`). -/
def tau01 (i : Fin a) (j : Fin b) : ℕ := (Finset.univ.filter fun k => G.e12 j k && G.e20 k i).card

/-- Triangles through the `V₁V₂` edge `jk`. -/
def tau12 (j : Fin b) (k : Fin c) : ℕ := (Finset.univ.filter fun i => G.e20 k i && G.e01 i j).card

/-- Triangles through the `V₂V₀` edge `ki`. -/
def tau20 (k : Fin c) (i : Fin a) : ℕ := (Finset.univ.filter fun j => G.e01 i j && G.e12 j k).card

end Tri

/-- **Fang–Xu 2026, inequality (4.2)** (arXiv:2609.20590): in a cluster, an arc `u → v` lies in at
least `t + m(u) − m(v)` triangles, where `m = |V_{i+1}| − out-degree`.  Stated for the `V₀ → V₁`
class; the other two are its rotations. -/
def Literature.FangXu.arcInequality : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), G.IsCluster t → ∀ i j, G.e01 i j = true →
    (t : ℤ) + (b - G.out0 i : ℕ) - (c - G.out1 j : ℕ) ≤ G.tau01 i j

/-- **Universal-part bound.**  If `V₀` is complete to `V₁ ∪ V₂`, then
`τ ≥ |V₀| · max(t|V₂|, |V₁|(|V₂| + t − |V₀|))`.

English proof.  Every triangle is `i, j, k` with `jk ∈ E(V₁,V₂)` and any `i`, so `τ = a · e(V₁,V₂)`.
A `V₂`-vertex has `deg = a + d_{V₁}(k) ≥ a + t`, so `e(V₁,V₂) ≥ tc`.  A `V₁`-vertex has
`deg = a + d_{V₂}(j) ≥ c + t`, so `e(V₁,V₂) ≥ b(c + t − a)`. -/
theorem universal_lower (t : ℕ) {a b c : ℕ} (G : Tri a b c) (hU : G.UniversalV0)
    (hG : G.IsCluster t) : a * max (t * c) (b * (c + t - a)) ≤ G.triangles := by
  sorry

/-- **The universal case is Fang–Xu.**  Under the orientation `a + t ≤ b`,
with `t ≤ a` and `t ≤ c` (every part of a cluster has `≥ t` vertices), the universal bound is at
least `fxMin t`.

English proof.  The bound increases in `b` and in `c`, so take `b = a + t` and `c = t`, giving
`a · max(t², (a+t)(2t−a)) = fxCluster t a`.  For `a ≤ 2t` that is `≥ fxMin t` by definition.  For
`a > 2t` it is `≥ a t² > 2t³ = fxCluster t t ≥ fxMin t`. -/
theorem universal_dir_ge_fxMin (t a b c : ℕ) (ha : t ≤ a) (hb : a + t ≤ b) (hc : t ≤ c) :
    fxMin t ≤ a * max (t * c) (b * (c + t - a)) := by
  sorry

/-- **Arc load.**  In a cluster, the three edges of any triangle carry at
least `3t` triangles between them, counted with multiplicity.  This is tight on every triangle of
the Fang–Xu cluster and of `anti234`.

English proof.  Fang–Xu's (4.2) gives `τ(uv) ≥ t + m(u) − m(v)` for an arc `u → v`, where `m` is
the number of missing out-neighbours.  Sum around the directed 3-cycle `i → j → k → i`; the `m`
terms cancel.  The same sum shows every closed directed walk `W` has load `≥ t|W|`, so
`τ ≥ t|f| / max_T f(T)` for every circulation `f ≥ 0` on the arcs.  On the Fang–Xu cluster the
class-constant circulation with ratios `γ = (p+t)α/t`, `β = p(p+t)α/e(H)` makes this tight. -/
theorem triangle_arc_load (t : ℕ) {a b c : ℕ} (G : Tri a b c) (hG : G.IsCluster t)
    (i : Fin a) (j : Fin b) (k : Fin c) (h : G.e01 i j && G.e12 j k && G.e20 k i) :
    3 * t ≤ G.tau01 i j + G.tau12 j k + G.tau20 k i := by
  sorry

/-- **Unoriented asymptotic conjecture.**  Every `t`-unbalanced cluster has
`≥ (3/2 − o(1)) t³` triangles.  The anti family (`anti_family`) attains it.  With Fang–Xu's
partition lemma this gives `f(n,t) ≥ (3 − o(1)) t³`, up from their `12/5`.

Evidence: the k-class search above (anti minimum `3/2`, `k ≤ 3`), and exact CP-SAT at `t = 2`
(minimum `12 = (3/2)·2³` over all unbalanced cells with sizes `≤ 7`). -/
def AnyClusterAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (a b c : ℕ) (G : Tri a b c), 0 < a → 0 < b → 0 < c →
    Unbalanced t a b c → G.IsCluster t → (3 / 2 - ε) * (t : ℝ) ^ 3 ≤ G.triangles

/-- **Oriented asymptotic conjecture.**  Every oriented cluster has
`≥ (φ − o(1)) t³` triangles, with `φ = (1+√5)/2`.  With `bes_eq_two_cDir`, this says
`f(n,t) = (1+√5 + o(1)) t³`: the Fang–Xu construction is asymptotically optimal.

Evidence: the k-class search above (dir minimum `φ`, `k ≤ 4`), the exact cells listed at
`ClusterConjecture`, and the universal case (`universal_dir_ge_fxMin`). -/
def DirClusterAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (a b c : ℕ) (G : Tri a b c),
    a + t ≤ b → G.IsCluster t → ((1 + Real.sqrt 5) / 2 - ε) * (t : ℝ) ^ 3 ≤ G.triangles

end LeanFormalizations.BesTriangles

namespace LeanFormalizations.BesTriangles

open Tri

/-- **Free padding.**  A cluster `E` on sizes `(a, b, c)` with
`|V₀| ≥ |V₂| + t` pads, at no cost, to a cluster on `(a, b + d₁, c + d₂)` oriented as
`|V₁| ≥ |V₀| + t`.  The `(5,7,5)` optimum at `t = 2` (`runs/c575.json`) is exactly the Fang–Xu-type
core `(5,2,3)` padded with `d₁ = 5`, `d₂ = 2`.  The orientation of the core is what makes padding
free: an anti core (`anti234`) has no part to play the role of `V₀`.

English proof.  Add `D₁` (`d₁` vertices) to `V₁` and `D₂` (`d₂` vertices) to `V₂`.  Make `V₀`
complete to `D₁`, `D₁` complete to `D₂`, `E`'s `V₁` complete to `D₂`, and put no other new edges
(no `D₁–E₂`, no `D₂–V₀`).  A triangle through `D₁` would need an edge `D₂–V₀` or `D₁–E₂`, and one
through `D₂` would need `D₂–V₀`, so the triangles are `E`'s.  Degrees: an `E₀`-vertex gains `d₁`
against a requirement that grew by `d₁`; an `E₁`-vertex gains `d₂` against `d₂`; `E₂` is unchanged.
A `D₁`-vertex has degree `a + d₂ ≥ (c + d₂) + t` by `c + t ≤ a`.  A `D₂`-vertex has degree
`b + d₁ ≥ a + t` by hypothesis. -/
theorem free_padding (t a b c d₁ d₂ : ℕ) (E : Tri a b c) (hE : E.IsCluster t) (hca : c + t ≤ a)
    (hd : a + t ≤ b + d₁) :
    ∃ H : Tri a (b + d₁) (c + d₂), H.IsCluster t ∧ H.triangles = E.triangles := by
  sorry

/-- The cluster condition on sub-parts `A ⊆ V₀`, `B ⊆ V₁`, `C ⊆ V₂`, with degrees counted inside. -/
def Tri.IsClusterOn {a b c : ℕ} (G : Tri a b c) (t : ℕ) (A : Finset (Fin a)) (B : Finset (Fin b))
    (C : Finset (Fin c)) : Prop :=
  (∀ i ∈ A, B.card + t ≤ (B.filter fun j => G.e01 i j).card + (C.filter fun k => G.e20 k i).card) ∧
  (∀ j ∈ B, C.card + t ≤ (A.filter fun i => G.e01 i j).card + (C.filter fun k => G.e12 j k).card) ∧
  (∀ k ∈ C, A.card + t ≤ (B.filter fun j => G.e12 j k).card + (A.filter fun i => G.e20 k i).card)

/-- No arc of the cyclic orientation enters `(A, B, C)` from outside. -/
def Tri.InClosed {a b c : ℕ} (G : Tri a b c) (A : Finset (Fin a)) (B : Finset (Fin b))
    (C : Finset (Fin c)) : Prop :=
  (∀ k ∉ C, ∀ i ∈ A, G.e20 k i = false) ∧ (∀ i ∉ A, ∀ j ∈ B, G.e01 i j = false) ∧
  (∀ j ∉ B, ∀ k ∈ C, G.e12 j k = false)

/-- **In-closed parts are clusters.**  In particular every source strong
component of a cluster is a cluster.  Every triangle is a directed 3-cycle, so it lies in a single
strong component, and `τ(H)` is the sum over the components of a topological order
`D₁, D₂, …`.  Each `D_j` is a *generalized* cluster with requirement `t + |E_{i+1}| − |E_{i−1}|` on
part `i`, where `E = D₁ ∪ … ∪ D_{j−1}`; the requirements always sum to `3t`.

English proof.  For `i ∈ A`, its in-neighbours all lie in `C` (closure), so its in-degree is
unchanged, while its missing out-neighbours inside `B` are at most those in `V₁`.  So
`d_in − m ≥ t` survives, which is the cluster condition.  Same for `B`, `C`. -/
theorem inClosed_isClusterOn (t : ℕ) {a b c : ℕ} (G : Tri a b c) (hG : G.IsCluster t)
    (A : Finset (Fin a)) (B : Finset (Fin b)) (C : Finset (Fin c)) (hcl : G.InClosed A B C) :
    G.IsClusterOn t A B C := by
  sorry

end LeanFormalizations.BesTriangles
