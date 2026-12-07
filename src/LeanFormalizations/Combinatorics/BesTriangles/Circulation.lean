/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.Universal

/-!
# The circulation bound `Φ ≤ τ`, and the unoriented `3/2` target

Fang–Xu's arc inequality `τ(uv) ≥ t + m(u) − m(v)` telescopes around any directed cycle.  So the
triangle indicator `y ≡ 1`, with potential `p = m`, is a *cycle cover*: every arc `a = u → v` has
`y(a) ≥ t + p(u) − p(v)`, where `y(a)` sums `y` over the triangles through `a`.  `Φ(G)` is the least
total weight of a fractional cycle cover.  By LP duality it is
`max { t|f| : f ≥ 0 a circulation on the arcs, f(T) ≤ 1 on every triangle }`, which is tight on the
Fang–Xu cluster (continuous limit) and on `anti234` (`Φ = 12`, `scripts/bes-triangles/phi.py check`).

Triangles and directed cycles each live inside one strong component, so `Φ` is the sum of the
components' values, and a component's value depends only on its digraph.
-/

namespace LeanFormalizations.BesTriangles

open Tri

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Whether `(i, j, k)` is a triangle. -/
def IsTri (p : Fin a × Fin b × Fin c) : Prop :=
  G.e01 p.1 p.2.1 = true ∧ G.e12 p.2.1 p.2.2 = true ∧ G.e20 p.2.2 p.1 = true

/-- A fractional cycle cover with potentials `p₀, p₁, p₂`. -/
def CycleCover (t : ℕ) (y : Fin a × Fin b × Fin c → ℝ) (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ)
    (p₂ : Fin c → ℝ) : Prop :=
  (∀ T, 0 ≤ y T) ∧ (∀ T, ¬ G.IsTri T → y T = 0) ∧
  (∀ i j, G.e01 i j = true → (t : ℝ) + p₀ i - p₁ j ≤ ∑ k, y (i, j, k)) ∧
  (∀ j k, G.e12 j k = true → (t : ℝ) + p₁ j - p₂ k ≤ ∑ i, y (i, j, k)) ∧
  (∀ k i, G.e20 k i = true → (t : ℝ) + p₂ k - p₀ i ≤ ∑ j, y (i, j, k))

/-- `Φ(G)`: the least total weight of a fractional cycle cover. -/
noncomputable def phi (t : ℕ) : ℝ :=
  sInf {v | ∃ y p₀ p₁ p₂, G.CycleCover t y p₀ p₁ p₂ ∧ v = ∑ T, y T}

end Tri

/-- **`Φ ≤ τ`.**

English proof.  Take `y` the indicator of triangles and `pᵢ = m`, the number of missing
out-neighbours.  For an arc `u → v` with `u ∈ Vᵢ`, `y(uv) = |N_in(u) ∩ N_out(v)| ≥ d_in(u) + d_out(v)
− |V_{i+2}| = d_in(u) − m(v) ≥ t + m(u) − m(v)`, the last step being the cluster condition at `u`.
The set is bounded below by `0`, so `sInf ≤ τ`. -/
theorem phi_le_triangles (t : ℕ) {a b c : ℕ} (G : Tri a b c) (hG : G.IsCluster t) :
    G.phi t ≤ G.triangles := by
  sorry

/-- **Unoriented circulation conjecture.**  Every `t`-unbalanced cluster
has `Φ ≥ (3/2 − o(1)) t³`.  With `phi_le_triangles` this implies `AnyClusterAsymptotic`, hence
`f(n,t) ≥ (3 − o(1)) t³`.  It is stronger than needed, but a proof would only have to build
circulations, never count triangles.

Evidence (t = 2, `runs/phi_t2.jsonl`).  Simulated annealing minimising `Φ` over clusters, three
seeds on each of the 96 unbalanced cells with sizes `≤ 6`, finds minimum `Φ = 12 = (3/2)·2³`,
attained only at the rotations of `(2,3,4)`.  `Φ` is strictly below `τ` on some clusters, e.g.
`Φ = 12`, `τ = 16` on cell `(2,4,3)`.  So the conjecture is not `τ ≥ 12` in disguise. -/
def PhiAnyAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (a b c : ℕ) (G : Tri a b c), 0 < a → 0 < b → 0 < c →
    Unbalanced t a b c → G.IsCluster t → (3 / 2 - ε) * (t : ℝ) ^ 3 ≤ G.phi t

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- The class-`i` arc sums `Σ (t + p(u) − p(v))₊` for integer potentials.  Each is a lower bound on
`Φ` (every triangle has one arc of each class), so `Ψ = min_p max_i` of them is a triangle-free
relaxation of `Φ`. -/
def arcSum01 (t : ℕ) (p₀ : Fin a → ℤ) (p₁ : Fin b → ℤ) : ℤ :=
  ∑ i, ∑ j, if G.e01 i j then max 0 ((t : ℤ) + p₀ i - p₁ j) else 0
def arcSum12 (t : ℕ) (p₁ : Fin b → ℤ) (p₂ : Fin c → ℤ) : ℤ :=
  ∑ j, ∑ k, if G.e12 j k then max 0 ((t : ℤ) + p₁ j - p₂ k) else 0
def arcSum20 (t : ℕ) (p₂ : Fin c → ℤ) (p₀ : Fin a → ℤ) : ℤ :=
  ∑ k, ∑ i, if G.e20 k i then max 0 ((t : ℤ) + p₂ k - p₀ i) else 0

end Tri

/-- The triangle-free relaxation at level `t`: every unbalanced cluster and every integer potential
have some class sum `≥ (3/2) t³`. -/
def PsiBoundAt (t : ℕ) : Prop :=
  ∀ (a b c : ℕ) (G : Tri a b c), Unbalanced t a b c → G.IsCluster t →
    ∀ (p₀ : Fin a → ℤ) (p₁ : Fin b → ℤ) (p₂ : Fin c → ℤ),
      3 * (t : ℤ) ^ 3 ≤ 2 * max (G.arcSum01 t p₀ p₁) (max (G.arcSum12 t p₁ p₂) (G.arcSum20 t p₂ p₀))

/-- Blow-up at `t = 5` of the 2-class graphon found by `scripts/bes-triangles/continuous_psi.py 2 anti`
(sizes `(2, 1, φ)·t` with `V₀ = 0.382 + 1.618`).  `V₀`'s first two vertices are complete to `V₁`;
the other eight see two `V₁`-vertices each, by a circulant; `V₁–V₂` and `V₂–V₀` are complete. -/
def psiW : Tri 10 5 8 where
  e01 i j := decide (i.val < 2) || decide (j.val = (2 * (i.val - 2)) % 5) ||
    decide (j.val = (2 * (i.val - 2) + 1) % 5)
  e12 _ _ := true
  e20 _ _ := true

theorem psiW_facts : psiW.IsCluster 5 ∧ Unbalanced 5 10 5 8 ∧ psiW.triangles = 208 ∧
    psiW.arcSum01 5 (fun i => if i.val < 2 then -5 else 6) (fun _ => 0) = 176 ∧
    psiW.arcSum12 5 (fun _ => 0) (fun _ => 1) = 160 ∧
    psiW.arcSum20 5 (fun _ => 1) (fun i => if i.val < 2 then -5 else 6) = 176 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- **Refuted**: the triangle-free relaxation fails at `t = 5` (class sums `176, 160, 176 < 187.5`,
while `τ = 208` and `Φ/t³ ≈ 1.54`).  Asymptotically the same graphon has `Ψ/t³ → 3/√5 ≈ 1.342`
(blow-ups: 1.371, 1.348, 1.346 at `t = 5, 8, 13`), and a dir 2-class graphon reaches
`6√3 − 9 ≈ 1.392`.  So a `3/2` proof must use the triangles, not only arcs and potentials. -/
theorem not_psiBoundAt_five : ¬ PsiBoundAt 5 := by
  intro h
  obtain ⟨hc, hu, -, h01, h12, h20⟩ := psiW_facts
  have := h 10 5 8 psiW hu hc (fun i => if i.val < 2 then -5 else 6) (fun _ => 0) (fun _ => 1)
  rw [h01, h12, h20] at this
  norm_num at this

end LeanFormalizations.BesTriangles

namespace LeanFormalizations.BesTriangles

open Tri

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- In- and out-requirement sums at a vertex for real potentials `p`, part by part.  For `i ∈ V₀`:
`in = Σ_{k → i} (t + p₂ k − p₀ i)₊` and `out = Σ_{i → j} (t + p₀ i − p₁ j)₊`. -/
def vsum0 (t : ℕ) (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ) : ℝ :=
  ∑ i, max (∑ k, if G.e20 k i then max 0 ((t : ℝ) + p₂ k - p₀ i) else 0)
           (∑ j, if G.e01 i j then max 0 ((t : ℝ) + p₀ i - p₁ j) else 0)
def vsum1 (t : ℕ) (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ) : ℝ :=
  ∑ j, max (∑ i, if G.e01 i j then max 0 ((t : ℝ) + p₀ i - p₁ j) else 0)
           (∑ k, if G.e12 j k then max 0 ((t : ℝ) + p₁ j - p₂ k) else 0)
def vsum2 (t : ℕ) (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ) : ℝ :=
  ∑ k, max (∑ j, if G.e12 j k then max 0 ((t : ℝ) + p₁ j - p₂ k) else 0)
           (∑ i, if G.e20 k i then max 0 ((t : ℝ) + p₂ k - p₀ i) else 0)

end Tri

/-- **Vertex-sum bound.**  For a fractional cycle cover `(y, p)`, the total
weight dominates each part's vertex sum.  So `Φ ≥ Ψ₅ := min_p max_i vsumᵢ(p)`.

English proof.  Each triangle has exactly one vertex in `Vᵢ`, so `Σ y = Σ_{x ∈ Vᵢ} Y(x)` with
`Y(x)` the weight of the triangles at `x`.  `Y(x) = Σ_{w → x} y(wx) ≥ Σ_{w → x} (t + p(w) − p(x))₊`
because each `y(wx) ≥ 0` and `≥ t + p(w) − p(x)`.  Likewise over out-arcs, so `Y(x) ≥ max(in, out)`. -/
theorem cover_ge_vsum (t : ℕ) {a b c : ℕ} (G : Tri a b c) (y : Fin a × Fin b × Fin c → ℝ)
    (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ) (h : G.CycleCover t y p₀ p₁ p₂) :
    G.vsum0 t p₀ p₁ p₂ ≤ ∑ T, y T ∧ G.vsum1 t p₀ p₁ p₂ ≤ ∑ T, y T ∧
      G.vsum2 t p₀ p₁ p₂ ≤ ∑ T, y T := by
  sorry

/-- **Vertex-sum conjecture.**  For every `t`-unbalanced cluster and every
real potential, some part has vertex sum `≥ (3/2) t³`.  This uses only the digraph, the degrees,
and a potential: no triangles.  Its LP dual is a capacitated circulation.  Each vertex `x` of `Vᵢ`
splits a part weight `λᵢ` (with `Σ λᵢ = 1`) as `αₓ + βₓ`, and an arc `u → v` has capacity
`α_v + β_u`.  The conjecture says some such circulation has `|f| ≥ (3/2)t²`.

Evidence.
- **Continuous limit.**  `scripts/bes-triangles/continuous_psi.py K MODE --vertex` with class-constant
  potentials gives minimum exactly `3/2` for `k = 1, 2, 3`, in both orientations
  (`runs/cont_psi5.jsonl`).
- **`t = 2`.**  Annealing over all 96 unbalanced cells with sizes `≤ 6`, three seeds each, gives
  minimum exactly `12` (`runs/psi5_t2.jsonl`).
- **Witness blow-ups.**  On every one tested it equals `Φ`, including `psiW`, where the per-class
  relaxation `Ψ` fails (`not_psiBoundAt_five`).  So the per-vertex `max` is exactly the coupling `Ψ`
  lacked. -/
def PsiVertexConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → 0 < a → 0 < b → 0 < c → Unbalanced t a b c →
    G.IsCluster t → ∀ (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ),
      3 * (t : ℝ) ^ 3 ≤ 2 * max (G.vsum0 t p₀ p₁ p₂) (max (G.vsum1 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂))

/-- **Wiring.**  The vertex-sum conjecture gives `τ ≥ (3/2)t³` for every
unbalanced cluster, exactly (not only asymptotically).  With Fang–Xu's partition lemma that is
`f(n,t) ≥ 3t³` for large `n`, against their `12/5`.

English proof.  The triangle indicator with `p = m` is a cycle cover (`phi_le_triangles`), so
`cover_ge_vsum` gives `vsumᵢ(m) ≤ τ` for each `i`; apply the conjecture at `p = m`. -/
theorem triangles_ge_of_psiVertex (h : PsiVertexConjecture) (t a b c : ℕ) (G : Tri a b c)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : Unbalanced t a b c)
    (hG : G.IsCluster t) : 3 * (t : ℝ) ^ 3 ≤ 2 * G.triangles := by
  sorry

end LeanFormalizations.BesTriangles
