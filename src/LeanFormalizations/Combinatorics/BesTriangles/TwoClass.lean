/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.Circulation

/-!
# The two-class strengthening of `PsiVertexConjecture`

The LP dual of `Ψ₅` (`PsiVertexConjecture`) is a circulation `f` with `f(u → v) ≤ α_v + β_u`, where each
vertex of `Vᵢ` splits a class budget `λᵢ` (`Σ λ = 1`) into an in-share `α` and an out-share `β`.  On
every optimal dual extracted so far (`scripts/bes-triangles/psi5_dual.py`), one class carries `λ = 0`, and in
the minimisers it is the class complete to both others.  Forcing `λ_U = 0` gives the **two-class
relaxation**: some single class `U` can be ignored, for every potential at once.

Evidence for `TwoClassConjecture` (all via `phi.py --psi5two` and `continuous_psi.py --two`):
* the `t = 2` annealing scan (84 runs, cells with sizes `≤ 5`) has minimum exactly `12`;
* the graphon search with `k ≤ 3` classes has minimum exactly `3/2`, in both orientations;
* on `psiW`, dropping `V₂` keeps the full `Ψ₅ = Φ ≈ 192.6 ≥ 187.5`.

Which `U` to drop is not a size rule.  Dropping the largest part fails on `psiW` (`171.8`), and
dropping the smallest part fails on `dropW` below.
-/

namespace LeanFormalizations.BesTriangles

open Tri

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- `vsum0`–`vsum2` for integer potentials, for decidable witnesses.  Each agrees with the real
version on the cast potentials. -/
def vsumZ0 (t : ℕ) (p₀ : Fin a → ℤ) (p₁ : Fin b → ℤ) (p₂ : Fin c → ℤ) : ℤ :=
  ∑ i, max (∑ k, if G.e20 k i then max 0 ((t : ℤ) + p₂ k - p₀ i) else 0)
           (∑ j, if G.e01 i j then max 0 ((t : ℤ) + p₀ i - p₁ j) else 0)
def vsumZ1 (t : ℕ) (p₀ : Fin a → ℤ) (p₁ : Fin b → ℤ) (p₂ : Fin c → ℤ) : ℤ :=
  ∑ j, max (∑ i, if G.e01 i j then max 0 ((t : ℤ) + p₀ i - p₁ j) else 0)
           (∑ k, if G.e12 j k then max 0 ((t : ℤ) + p₁ j - p₂ k) else 0)
def vsumZ2 (t : ℕ) (p₀ : Fin a → ℤ) (p₁ : Fin b → ℤ) (p₂ : Fin c → ℤ) : ℤ :=
  ∑ k, max (∑ j, if G.e12 j k then max 0 ((t : ℤ) + p₁ j - p₂ k) else 0)
           (∑ i, if G.e20 k i then max 0 ((t : ℤ) + p₂ k - p₀ i) else 0)

end Tri

/-- **Two-class conjecture** (believed).  Every unbalanced cluster has a class that can be
dropped: for *every* real potential, one of the other two classes already has
`Σ max(in, out) ≥ (3/2) t³`.  Equivalently, the `Ψ₅` dual can be taken with `λ_U = 0` for one `U`.

English sketch of what a proof must do: build a circulation in which the vertices of `U` are free
relays.  An arc `x → u` into `U` is paid by `β_x`, an arc `u → z` out of `U` by `α_z`, and a
`V_{U+1} → V_{U−1}` arc by both of its endpoints.  In the universal case (`U` complete to both
others), routing a uniform flow `γ` on the bipartite graph `B` between the other two classes
through `U` gives `3t·γ·e(B)`.  Here `γ(1 + (Δ_in(B) + Δ_out(B))/|U|) ≤ 1`, which is exact on
`K(2,2,4)` at `t = 2`.  Evidence: see the module docstring. -/
def TwoClassConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → 0 < a → 0 < b → 0 < c → Unbalanced t a b c →
    G.IsCluster t →
      (∀ (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ),
        3 * (t : ℝ) ^ 3 ≤ 2 * max (G.vsum1 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂)) ∨
      (∀ (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ),
        3 * (t : ℝ) ^ 3 ≤ 2 * max (G.vsum0 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂)) ∨
      (∀ (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ),
        3 * (t : ℝ) ^ 3 ≤ 2 * max (G.vsum0 t p₀ p₁ p₂) (G.vsum1 t p₀ p₁ p₂))

/-- Wiring: the two-class conjecture implies `PsiVertexConjecture`, since a max over two classes is
at most the max over all three. -/
theorem psiVertex_of_twoClass (h : TwoClassConjecture) : PsiVertexConjecture := by
  intro t a b c G ht ha hb hc hu hG p₀ p₁ p₂
  rcases h t a b c G ht ha hb hc hu hG with h | h | h <;> refine (h p₀ p₁ p₂).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · exact le_max_right _ _
  · exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  · exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Arc counts per class. -/
def arcs01 : ℕ := (Finset.univ.filter fun q : Fin a × Fin b => G.e01 q.1 q.2 = true).card
def arcs12 : ℕ := (Finset.univ.filter fun q : Fin b × Fin c => G.e12 q.1 q.2 = true).card
def arcs20 : ℕ := (Finset.univ.filter fun q : Fin c × Fin a => G.e20 q.1 q.2 = true).card

/-- Incident arc density of class `U`: the densities of its in-class and its out-class, summed. -/
noncomputable def incDens (U : Fin 3) : ℝ :=
  let d01 : ℝ := G.arcs01 / (a * b)
  let d12 : ℝ := G.arcs12 / (b * c)
  let d20 : ℝ := G.arcs20 / (c * a)
  ![d20 + d01, d01 + d12, d12 + d20] U

/-- Class `U` can be dropped: for every real potential, one of the other two classes has
`Σ max(in, out) ≥ (3/2) t³`.  This is the `Ψ₅` dual with `λ_U = 0`. -/
def DropBound (t : ℕ) (U : Fin 3) : Prop :=
  ∀ (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ),
    3 * (t : ℝ) ^ 3 ≤ 2 * ![max (G.vsum1 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂),
                            max (G.vsum0 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂),
                            max (G.vsum0 t p₀ p₁ p₂) (G.vsum1 t p₀ p₁ p₂)] U

end Tri

/-- **Densest-class rule** (believed).  The class with the largest incident arc density can be
dropped.  It is the class closest to "complete to both neighbours", which is the class the optimal
duals zero out in the minimisers.

Evidence (`phi.py --psi5dense`, `continuous_psi.py --two --drop U --dense`):
* annealing at `t = 2, 3, 4` (all unbalanced cells with sizes in `2..5`, `3..7`, `4..8`) has minimum
  exactly `(3/2)t³`, attained at `K(t, t, 2t)` (and at the anti cell `(4, 6, 8)` for `t = 4`);
* the `k = 2` graphon search, with each `U` forced densest, in both orientations: minimum exactly
  `3/2`;
* it picks `V₂` on `psiW` (`192.6 ≥ 187.5`) and on `dropW` (`100.5 ≥ 96`), where the smallest-part
  rule fails. -/
def TwoClassDense : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → 0 < a → 0 < b → 0 < c → Unbalanced t a b c →
    G.IsCluster t → ∀ U : Fin 3, (∀ i, G.incDens i ≤ G.incDens U) → G.DropBound t U

/-- Wiring (sorry): take `U` an argmax of `incDens` over `Fin 3`, and unfold `DropBound`
into the three disjuncts of `TwoClassConjecture`. -/
theorem twoClass_of_dense (h : TwoClassDense) : TwoClassConjecture := by
  sorry

/-- **Universal case** (believed).  If `V₁` is complete to `V₀` and `V₂`, then `V₁` can be dropped.

English proof sketch (finished for biregular `B`).  Let `B` be the arcs `V₂ → V₀`, and `g ≥ 0` a
flow on `B`.  Route it through `V₁` uniformly: `f(x → u) = g_in(x)/b` and `f(u → z) = g_out(z)/b`.
Set `β_x = g_in(x)/b` and `α_z = g_out(z)/b`, and give each `B`-arc the rest of its endpoints'
budgets.  Feasibility then needs only `g(zx) + (g_in(x) + g_out(z))/b ≤ 1` (with `λ₀ + λ₂ = 1`), and
the dual value is `3t|g|`.

For biregular `B` (degrees `d` on `V₀`, `e` on `V₂`), uniform `g = b/(b + d + e)` gives
`|g| = b·e(B)/(b + d + e)`.  The cluster conditions force `b ≥ t`, `d ≥ t`, `e ≥ a + t − b`, `a ≥ t`.
At `a = b = t` this is `t²c/(2t + c) ≥ t²/2` iff `c ≥ 2t`, which is exactly the unbalance; equality
holds at `K(t, t, 2t)`.  Irregular `B` needs a non-uniform `g`, which is still open. -/
theorem universal_dropBound (t a b c : ℕ) (G : Tri a b c) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hu : Unbalanced t a b c) (hG : G.IsCluster t)
    (h01 : ∀ i j, G.e01 i j = true) (h12 : ∀ j k, G.e12 j k = true) : G.DropBound t 1 := by
  sorry

/-- **Uniform vertex conjecture** (believed).  Every vertex counts once:
`Σ_{x ∈ V} max(inₓ, outₓ) ≥ (9/2) t³` for every real potential.  This is the `Ψ₅` dual with
`λ = (1/3, 1/3, 1/3)`.  After scaling, every vertex has a unit budget split into an in-share `αₓ` and
an out-share `βₓ`, arc `u → v` has capacity `α_v + β_u`, and the claim is a circulation with
`|f| ≥ (9/2) t²`.  No class is distinguished.

Evidence (`phi.py --psi5mean`, `continuous_psi.py K MODE --vertex --mean`):
* annealing at `t = 2` (96 runs) and `t = 3` (60 runs) has minimum exactly `(9/2) t³`, at `K(t, t, 2t)`;
* restricted to nonnegative combinations of three canonical circulations (matrix balancing, forward
  and backward stationary walks), with LP-chosen splits, it still has minimum exactly `(9/2) t³` at
  `t = 2, 3, 4`.  It also clears `psiW` (`572.5 ≥ 562.5`) and matches `dropW` (`301.6`) exactly;
* the graphon search with `k ≤ 3` classes, both orientations, has minimum exactly `3/2` per third;
* on `anti234`, `K(2,2,4)`, `psiW` and `dropW` it matches the max-over-classes `Ψ₅` exactly
  (`12, 12, 192.6, 100.5`).
At every tight example, every vertex is balanced (`in = out`) at the optimal potential. -/
def UniformVertexConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → 0 < a → 0 < b → 0 < c → Unbalanced t a b c →
    G.IsCluster t → ∀ (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ),
      9 * (t : ℝ) ^ 3 ≤ 2 * (G.vsum0 t p₀ p₁ p₂ + G.vsum1 t p₀ p₁ p₂ + G.vsum2 t p₀ p₁ p₂)

/-- Wiring: the uniform conjecture implies `PsiVertexConjecture`, since a sum of three is at most
three times their max. -/
theorem psiVertex_of_uniform (h : UniformVertexConjecture) : PsiVertexConjecture := by
  intro t a b c G ht ha hb hc hu hG p₀ p₁ p₂
  have := h t a b c G ht ha hb hc hu hG p₀ p₁ p₂
  have h0 := le_max_left (G.vsum0 t p₀ p₁ p₂) (max (G.vsum1 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂))
  have h1 := (le_max_left (G.vsum1 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂)).trans
    (le_max_right (G.vsum0 t p₀ p₁ p₂) _)
  have h2 := (le_max_right (G.vsum1 t p₀ p₁ p₂) (G.vsum2 t p₀ p₁ p₂)).trans
    (le_max_right (G.vsum0 t p₀ p₁ p₂) _)
  nlinarith

/-- The **drop-the-smallest-part** rule, for integer potentials with `V₁` the smallest part.  This
is a special case of the rule "drop the smallest class", and the rule implies it by rotation and by
casting the potentials. -/
def DropSmallestZ : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), Unbalanced t a b c → G.IsCluster t → b ≤ a → b ≤ c →
    ∀ (p₀ : Fin a → ℤ) (p₁ : Fin b → ℤ) (p₂ : Fin c → ℤ),
      3 * (t : ℤ) ^ 3 ≤ 2 * max (G.vsumZ0 t p₀ p₁ p₂) (G.vsumZ2 t p₀ p₁ p₂)

/-- Blow-up at `t = 4` of the 2-class anti graphon from `continuous_psi.py 2 anti --two --drop 1`
(value `1.3817 < 3/2`).  `V₁` (size 4) is the smallest part.  `V₁ → V₂ → V₀` are complete, and each
`V₀` vertex misses one of `V₁`'s first two vertices, alternately. -/
def dropW : Tri 8 4 5 where
  e01 i j := decide (2 ≤ j.val) || decide (j.val = i.val % 2)
  e12 _ _ := true
  e20 _ _ := true

/-- The potential `p₀ ≡ 2`, `p₁ = (−4, −4, 5, 6)`, `p₂ ≡ 0` gives each `V₀` vertex `max(10, 11)` and
each `V₂` vertex `max(19, 16)`.  The dropped class `V₁` would cost `175`, and the full
`Ψ₅(dropW) ≈ 100.5 ≥ 96`, so `PsiVertexConjecture` survives. -/
theorem dropW_facts : dropW.IsCluster 4 ∧ Unbalanced 4 8 4 5 ∧
    dropW.vsumZ0 4 (fun _ => 2) ![-4, -4, 5, 6] (fun _ => 0) = 88 ∧
    dropW.vsumZ2 4 (fun _ => 2) ![-4, -4, 5, 6] (fun _ => 0) = 95 ∧
    dropW.vsumZ1 4 (fun _ => 2) ![-4, -4, 5, 6] (fun _ => 0) = 175 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_, ?_⟩ <;> native_decide

/-- **Refuted**: dropping the smallest part does not work.  On `dropW`,
`max(88, 95) = 95 < 96 = (3/2)·4³`. -/
theorem not_dropSmallestZ : ¬ DropSmallestZ := by
  intro h
  obtain ⟨hc, hu, h0, h2, -⟩ := dropW_facts
  have := h 4 8 4 5 dropW hu hc (by norm_num) (by norm_num) (fun _ => 2) ![-4, -4, 5, 6] (fun _ => 0)
  rw [h0, h2] at this
  norm_num at this

/-- Witness that kills the **random-walk dual** (`scripts/bes-triangles/walk_bound.py`).  The candidate
circulation is `f = f_fwd + f_bwd`, built from forward and backward stationary walk measures inside
strong components, with `λᵢ = max_{Vᵢ}(α + β)`.  Here it gives only `4.69`, while `Ψ₅ ≈ 15.02 ≥ 12`.
The stationary measure piles onto the low-degree vertices, and `λ = max` pays for that pile on the
whole class. -/
def walkW : Tri 3 4 5 where
  e01 i j := decide (i.val < 2) || decide (j.val = 3)
  e12 j k := decide (j.val < 3) || decide (k.val ≠ 3)
  e20 k i := decide (k.val % 2 = 1) || decide (i.val = 2)

theorem walkW_facts : walkW.IsCluster 2 ∧ Unbalanced 2 3 4 5 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide⟩ <;> decide

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Arc flows `f(u → v) = κ(u → v)·(1 + θ(v) − θ(u))` from a vertex potential `θ`, on the kept arcs
`κ` (`κ = 1` keeps an arc, `κ = 0` drops it). -/
def thFlow01 (κ : Fin a → Fin b → Bool) (θ₀ : Fin a → ℝ) (θ₁ : Fin b → ℝ) (i : Fin a) (j : Fin b) : ℝ :=
  if G.e01 i j && κ i j then 1 + θ₁ j - θ₀ i else 0
def thFlow12 (κ : Fin b → Fin c → Bool) (θ₁ : Fin b → ℝ) (θ₂ : Fin c → ℝ) (j : Fin b) (k : Fin c) : ℝ :=
  if G.e12 j k && κ j k then 1 + θ₂ k - θ₁ j else 0
def thFlow20 (κ : Fin c → Fin a → Bool) (θ₂ : Fin c → ℝ) (θ₀ : Fin a → ℝ) (k : Fin c) (i : Fin a) : ℝ :=
  if G.e20 k i && κ k i then 1 + θ₀ i - θ₂ k else 0

/-- The flows above conserve at every vertex. -/
def ThCirculation (κ₀ : Fin a → Fin b → Bool) (κ₁ : Fin b → Fin c → Bool) (κ₂ : Fin c → Fin a → Bool)
    (θ₀ : Fin a → ℝ) (θ₁ : Fin b → ℝ) (θ₂ : Fin c → ℝ) : Prop :=
  (∀ i, ∑ k, G.thFlow20 κ₂ θ₂ θ₀ k i = ∑ j, G.thFlow01 κ₀ θ₀ θ₁ i j) ∧
  (∀ j, ∑ i, G.thFlow01 κ₀ θ₀ θ₁ i j = ∑ k, G.thFlow12 κ₁ θ₁ θ₂ j k) ∧
  (∀ k, ∑ j, G.thFlow12 κ₁ θ₁ θ₂ j k = ∑ i, G.thFlow20 κ₂ θ₂ θ₀ k i)

/-- Total flow `|f|`. -/
def thTotal (κ₀ : Fin a → Fin b → Bool) (κ₁ : Fin b → Fin c → Bool) (κ₂ : Fin c → Fin a → Bool)
    (θ₀ : Fin a → ℝ) (θ₁ : Fin b → ℝ) (θ₂ : Fin c → ℝ) : ℝ :=
  (∑ i, ∑ j, G.thFlow01 κ₀ θ₀ θ₁ i j) + (∑ j, ∑ k, G.thFlow12 κ₁ θ₁ θ₂ j k) +
    ∑ k, ∑ i, G.thFlow20 κ₂ θ₂ θ₀ k i

end Tri

/-- **Laplacian dual** (weak duality; sorry).  Take `θ` with values in `[0, 1]` and kept arcs `κ`
such that `f = 1 + θ_v − θ_u` is a circulation on the kept arcs.  Then `Σₓ max(inₓ, outₓ) ≥ t|f|` for
every potential.

English proof: put `αₓ = θₓ` and `βₓ = 1 − θₓ`.  Then `max(inₓ, outₓ) ≥ αₓ inₓ + βₓ outₓ`, and
summing over `x` gives `Σ_arcs (α_v + β_u)(t + p_u − p_v)₊`.  Drop the arcs outside `κ` (each term is
`≥ 0`).  On a kept arc `f(uv) = α_v + β_u ≥ 0`, so the sum is `≥ Σ f(uv)(t + p_u − p_v) = t|f|`,
because the potential telescopes against a circulation. -/
theorem uniform_of_thDual (t a b c : ℕ) (G : Tri a b c) (κ₀ : Fin a → Fin b → Bool)
    (κ₁ : Fin b → Fin c → Bool) (κ₂ : Fin c → Fin a → Bool) (θ₀ : Fin a → ℝ) (θ₁ : Fin b → ℝ)
    (θ₂ : Fin c → ℝ) (h0 : ∀ i, 0 ≤ θ₀ i ∧ θ₀ i ≤ 1) (h1 : ∀ j, 0 ≤ θ₁ j ∧ θ₁ j ≤ 1)
    (h2 : ∀ k, 0 ≤ θ₂ k ∧ θ₂ k ≤ 1) (hc : G.ThCirculation κ₀ κ₁ κ₂ θ₀ θ₁ θ₂)
    (p₀ : Fin a → ℝ) (p₁ : Fin b → ℝ) (p₂ : Fin c → ℝ) :
    (t : ℝ) * G.thTotal κ₀ κ₁ κ₂ θ₀ θ₁ θ₂ ≤
      G.vsum0 t p₀ p₁ p₂ + G.vsum1 t p₀ p₁ p₂ + G.vsum2 t p₀ p₁ p₂ := by
  sorry

/-- **Spectral conjecture** (believed).  Some potential `θ` (any real values) makes
`f = 1 + θ_v − θ_u` a circulation on the arcs inside strong components, with `|f| ≥ (9/2) t²`.

Solving `Lθ = o − io` on each strong component (`L` the undirected Laplacian, `o − io` the
out-minus-in degree) gives `|f| = e − dᵀL⁺d = ‖Π_Z 𝟙‖²`.  That is the squared length of the
projection of the all-ones arc vector onto the cycle space, so the claim is that some real
circulation `c` has `(Σ c)² ≥ (9/2) t² Σ c²`.

Evidence (`scripts/bes-triangles/laplace_bound.py search`): annealing directly against `e − dᵀL⁺d` at
`t = 2, 3, 4` (396 runs, sizes up to `2t + 2`) has minimum exactly `(9/2) t²`, always at `θ`-range
`1/2`.  That is the range where `uniform_of_thDual` applies, after the shift
`θ ↦ θ − min θ`.  `anti234`, `K(2,2,4)` and `fx_t2_p3` are exact: the Laplacian `θ` reproduces the LP
dual.

When the range exceeds 1, the `θ`-form is not a valid dual.  This happened on 71 of 287 scan
clusters, all at least 12% above target.  There, clipping `θ` to a unit window and taking the
max circulation under capacities `1 + θ_v − θ_u` still clears the target on all 287.

Graphons (`continuous_spec.py`, class-quotient Laplacian per strong component): with `k = 1, 2, 3`, in
both orientations, the minimum is exactly `9/2`, always at range `1/2`.  The balanced sibling fails:
annealing finds `40 < 40.5` on `(4, 4, 4)` at `t = 3`, so the unbalance hypothesis is used.

Equivalent forms: `e − dᵀL⁺d = max_c (2Σc − Σc²)` over real circulations `c`.  At the extremals the
triangle circulation `c = τ(·)` attains the optimum: `Σ_a τ(a)² = 2τ²/t²` on `anti234` (72) and on
`K(2,2,4)` (128). -/
def SpectralConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → 0 < a → 0 < b → 0 < c → Unbalanced t a b c →
    G.IsCluster t → ∃ (κ₀ : Fin a → Fin b → Bool) (κ₁ : Fin b → Fin c → Bool)
      (κ₂ : Fin c → Fin a → Bool) (θ₀ : Fin a → ℝ) (θ₁ : Fin b → ℝ) (θ₂ : Fin c → ℝ),
      G.ThCirculation κ₀ κ₁ κ₂ θ₀ θ₁ θ₂ ∧ 9 * (t : ℝ) ^ 2 ≤ 2 * G.thTotal κ₀ κ₁ κ₂ θ₀ θ₁ θ₂

/-- **The `k = 1` case of `SpectralConjecture`** (believed; proof via `DecoupledClassBound`), at `t = 1` scale.  With part sizes
`n₀, n₁, n₂` and densities `A₀, A₁, A₂ ∈ [0, 1]` (quasi-random), the class quotient is one weighted
3-cycle.  Its cycle-space projection is the uniform cycle flow, so `e − dᵀL⁺d = 9 / Σᵢ 1/Wᵢ` with
`Wᵢ = nᵢ nᵢ₊₁ Aᵢ`.  The claim is `Σ 1/Wᵢ ≤ 2` (the earlier helper `Σ t²/eᵢ ≤ 2`).  It is tight at
`K(1,1,2)` and along the anti family.  The hypotheses are the cluster conditions and the unbalance. -/
def ClassLevelHelper : Prop :=
  ∀ n₀ n₁ n₂ A₀ A₁ A₂ : ℝ, 0 < n₀ → 0 < n₁ → 0 < n₂ → 0 < A₀ → 0 < A₁ → 0 < A₂ →
    A₀ ≤ 1 → A₁ ≤ 1 → A₂ ≤ 1 →
    n₁ + 1 ≤ A₀ * n₁ + A₂ * n₂ → n₂ + 1 ≤ A₀ * n₀ + A₁ * n₂ → n₀ + 1 ≤ A₁ * n₁ + A₂ * n₀ →
    1 ≤ max n₀ (max n₁ n₂) - min n₀ (min n₁ n₂) →
    1 / (n₀ * n₁ * A₀) + 1 / (n₁ * n₂ * A₁) + 1 / (n₂ * n₀ * A₂) ≤ 2

/-- **Decoupled `k = 1` bound** (believed; English proof below).  Each `Wᵢ` of
`ClassLevelHelper` has its own lower bound `Lᵢ`, and `Σ 1/Lᵢ ≤ 2` already holds:
`L₀ = max n₁ (n₀(n₁+1−n₂))`, `L₁ = max n₂ (n₁(n₂+1−n₀))`, `L₂ = max n₀ (n₂(n₀+1−n₁))`.  So the
coupling between the three classes is not needed at `k = 1`.  Equality holds at `(1,1,2)` and
`(1,3/2,2)` (`L = (3/2, 3, 1)`).

Proof.  The statement is invariant under the rotation `n₀ → n₁ → n₂ → n₀`, so assume `n₀ = a` is
the minimum, with `M = max ≥ a + 1` and `a ≥ 1`.
* Case `n₀ ≤ n₁ ≤ n₂` (`a ≤ b ≤ c`, `c ≥ a+1`): `L₀ ≥ b`, `L₁ ≥ b(c+1−a) ≥ 2b`, `L₂ ≥ a ≥ 1`.
  If `b ≥ 3/2`, the sum is `≤ 3/(2b) + 1 ≤ 2`.  If `b < 3/2`, then `a+1−b > 1/2`, and
  `L₂ ≥ c(a+1−b) ≥ (a+1)(a+1−b) ≥ 2(2−b)`, the last step because it increases in `a ≥ 1`.  So the
  sum is `≤ 3/(2b) + 1/(2(2−b))`, and `≤ 2` iff `2(2b−3)(b−1) ≤ 0`, true on `[1, 3/2]`.
* Case `n₀ ≤ n₂ ≤ n₁` (`a ≤ b ≤ c`, `n₂ = b`, `n₁ = c`): `L₀ ≥ c`, `L₁ ≥ c(b+1−a) ≥ c`,
  `L₂ ≥ a`.  The sum is `≤ 2/(a+1) + 1/a`, and `≤ 2` iff `(2a+1)(a−1) ≥ 0`. ∎

Evidence: `2·10⁶` random samples peak at `1.9943`; SLSQP on the coupled problem
(`ClassLevelHelper`) peaks at exactly `2` at the two equality points in all six size orders. -/
def DecoupledClassBound : Prop :=
  ∀ n₀ n₁ n₂ : ℝ, 1 ≤ n₀ → 1 ≤ n₁ → 1 ≤ n₂ →
    1 ≤ max n₀ (max n₁ n₂) - min n₀ (min n₁ n₂) →
    1 / max n₁ (n₀ * (n₁ + 1 - n₂)) + 1 / max n₂ (n₁ * (n₂ + 1 - n₀)) +
      1 / max n₀ (n₂ * (n₀ + 1 - n₁)) ≤ 2

theorem decoupledClassBound : DecoupledClassBound := by
  sorry

/-- The cluster constraints give each `Wᵢ` its decoupled lower bound (believed).

Proof.  `A ≤ 1` in constraint 1 gives `n₂ + 1 ≤ A₀n₀ + n₂`, so `n₀ ≥ 1`; likewise `n₁, n₂ ≥ 1`.
`W₀ = n₁·(A₀n₀)`, and constraint 1 gives `A₀n₀ ≥ n₂ + 1 − A₁n₂ ≥ 1`, so `W₀ ≥ n₁`.  Also
`W₀ = n₀·(A₀n₁)`, and constraint 0 gives `A₀n₁ ≥ n₁ + 1 − A₂n₂ ≥ n₁ + 1 − n₂`, so
`W₀ ≥ n₀(n₁+1−n₂)`.  Rotate for `W₁` (constraints 2 and 1) and `W₂` (constraints 0 and 2).  Then
`1/Wᵢ ≤ 1/Lᵢ` termwise, since `Lᵢ ≥ 1 > 0`. ∎ -/
theorem classLevel_of_decoupled (h : DecoupledClassBound) : ClassLevelHelper := by
  sorry

/-- **`ClassLevelHelper` holds** (the `k = 1` graphon case of `SpectralConjecture`), via the
decoupled bound. -/
theorem classLevelHelper : ClassLevelHelper := classLevel_of_decoupled decoupledClassBound

/-- Witness that kills the **max-entropy (matrix-balancing) circulation** as a lone dual for
`UniformVertexConjecture` (`scripts/bes-triangles/shape_bound.py bal`).  With the per-vertex splits left to the
LP it reaches only `107.2 < 121.5 = (9/2)·27`, while the true uniform value is `126.8`.  The forward
walk alone gives `72`, the backward walk alone gives `121.5`, and all three combined give `126.0`.
`V₀ → V₁ → V₂` are complete; `V₂ → V₀` has rows `100, 111, 011, 111`. -/
def balW : Tri 3 6 4 where
  e01 _ _ := true
  e12 _ _ := true
  e20 k i := decide (k.val % 2 = 1) || (decide (k.val = 0) && decide (i.val = 0)) ||
    (decide (k.val = 2) && decide (1 ≤ i.val))

theorem balW_facts : balW.IsCluster 3 ∧ Unbalanced 3 3 6 4 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide⟩ <;> decide

end LeanFormalizations.BesTriangles
