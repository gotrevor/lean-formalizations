/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.Universal

/-!
# Arc codegrees: the triangle circulation and the minimum-triangle route

`τ(a)` is the number of triangles through the arc `a`.  The cluster condition gives every arc
`u → v` the bound `τ(u → v) + in(v) ≥ t + in(u)`, which telescopes around a triangle to
`Σ_{a∈T} τ(a) ≥ 3t` (`triangle_cod_sum_ge`).  So any upper bound of the form
`t² · Σ_{a∈T} τ(a) ≤ 2τ` for a single triangle `T` gives the 3/2 bound directly
(`triangles_ge_of_minTriangle`), with no LP relaxation in between.

Averaging over all triangles (the triangle circulation, `TriCirculationBound`) is too much: the
heavy-part cluster `triW` breaks it.  The minimum triangle (`MinTriangleConjecture`) survives.
-/

namespace LeanFormalizations.BesTriangles

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Triangles through the arc `i → j` of `V₀ → V₁` (zero when it is not an arc). -/
def cod01 (i : Fin a) (j : Fin b) : ℕ :=
  if G.e01 i j then (Finset.univ.filter fun k => G.e12 j k && G.e20 k i).card else 0

/-- Triangles through the arc `j → k` of `V₁ → V₂`. -/
def cod12 (j : Fin b) (k : Fin c) : ℕ :=
  if G.e12 j k then (Finset.univ.filter fun i => G.e20 k i && G.e01 i j).card else 0

/-- Triangles through the arc `k → i` of `V₂ → V₀`. -/
def cod20 (k : Fin c) (i : Fin a) : ℕ :=
  if G.e20 k i then (Finset.univ.filter fun j => G.e01 i j && G.e12 j k).card else 0

/-- `Σ_a τ(a)²`, the squared norm of the triangle circulation. -/
def codSq : ℕ :=
  (∑ i, ∑ j, G.cod01 i j ^ 2) + (∑ j, ∑ k, G.cod12 j k ^ 2) + ∑ k, ∑ i, G.cod20 k i ^ 2

/-- In-degrees along the cycle: `V₀` from `V₂`, `V₁` from `V₀`, `V₂` from `V₁`. -/
def in0 (i : Fin a) : ℕ := (Finset.univ.filter fun k => G.e20 k i).card
def in1 (j : Fin b) : ℕ := (Finset.univ.filter fun i => G.e01 i j).card
def in2 (k : Fin c) : ℕ := (Finset.univ.filter fun j => G.e12 j k).card

end Tri

/-- **Arc codegree bound** (believed; English proof).  In a `t`-cluster every arc `u → v`
has `τ(u → v) + in(v) ≥ t + in(u)`.

Proof (arc `i → j`, the others rotate).  `τ(i → j) = |N⁺(j) ∩ N⁻(i)|` inside `V₂`, which is at
least `out(j) + in(i) − c`.  The cluster condition at `j` is `in(j) + out(j) ≥ c + t`.  Adding,
`τ(i → j) + in(j) ≥ t + in(i)`. ∎ -/
theorem cod01_ge {t a b c : ℕ} (G : Tri a b c) (hG : G.IsCluster t) (i : Fin a) (j : Fin b)
    (h : G.e01 i j = true) : t + G.in0 i ≤ G.cod01 i j + G.in1 j := by
  sorry

theorem cod12_ge {t a b c : ℕ} (G : Tri a b c) (hG : G.IsCluster t) (j : Fin b) (k : Fin c)
    (h : G.e12 j k = true) : t + G.in1 j ≤ G.cod12 j k + G.in2 k := by
  sorry

theorem cod20_ge {t a b c : ℕ} (G : Tri a b c) (hG : G.IsCluster t) (k : Fin c) (i : Fin a)
    (h : G.e20 k i = true) : t + G.in2 k ≤ G.cod20 k i + G.in0 i := by
  sorry

/-- **Telescoping**: in a `t`-cluster, the three arcs of any triangle carry at least `3t`
triangles in total.  Sum the three arc bounds; the in-degrees cancel around the cycle.  It is tight
on the balanced `K(t,t,t)` and on `anti234`, but not on `K(t,t,2t)` (`4t` there). -/
theorem triangle_cod_sum_ge {t a b c : ℕ} (G : Tri a b c) (hG : G.IsCluster t) (i : Fin a)
    (j : Fin b) (k : Fin c) (h₀ : G.e01 i j = true) (h₁ : G.e12 j k = true)
    (h₂ : G.e20 k i = true) : 3 * t ≤ G.cod01 i j + G.cod12 j k + G.cod20 k i := by
  have := cod01_ge G hG i j h₀
  have := cod12_ge G hG j k h₁
  have := cod20_ge G hG k i h₂
  omega

/-- **Triangle-circulation bound** (refuted by `not_triCirculationBound`):
`t² Σ_a τ(a)² ≤ 2τ²`.  With `triangle_cod_sum_ge` it would give `τ ≥ (3/2) t³`.  It is the
statement that the triangle circulation alone certifies `SpectralConjecture`.  It holds with
equality on `anti234`, `K(t,t,2t)` and every `t = 2, 3, 4` anneal (`laplace_bound.py trisearch`),
but `k = 2` graphons drop to `4.26 < 9/2` (`continuous_spec.py 2 anti --tri`). -/
def TriCirculationBound : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    t ^ 2 * G.codSq ≤ 2 * G.triangles ^ 2

/-- Heavy-part cluster that kills `TriCirculationBound` at `t = 6`.  It is the integer form of the
`k = 2` graphon minimiser.  `V₀ = X₁ ∪ X₂` with `|X₁| = 6`, `|X₂| = 50`; `V₁ = {y₀} ∪ Y₁` with
`|Y₁| = 5`; `|V₂| = 11`.  `X₁ → V₁` is complete, `X₂ → y₀` only, and `V₁ → V₂ → V₀` is complete.
The `X₂ y₀ V₂` triangles have codegree-sum `11 + 56 + 1 = 68`, far above `2τ/t² ≈ 52.6`, and they dominate
the average.  The bound itself has slack: `τ = 946 ≈ 4.4 t³`. -/
def triW : Tri 56 6 11 where
  e01 i j := decide (i.val < 6) || decide (j.val = 0)
  e12 _ _ := true
  e20 _ _ := true

theorem triW_facts : triW.IsCluster 6 ∧ Unbalanced 6 56 6 11 ∧ triW.triangles = 946 ∧
    triW.codSq = 49808 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_⟩ <;> native_decide

theorem not_triCirculationBound : ¬ TriCirculationBound := by
  intro h
  have := h 6 56 6 11 triW (by norm_num) triW_facts.2.1 triW_facts.1
  rw [triW_facts.2.2.1, triW_facts.2.2.2] at this
  norm_num at this

/-- **Minimum-triangle conjecture** (believed).  Every unbalanced `t`-cluster has a triangle
`T` with `t² Σ_{a∈T} τ(a) ≤ 2τ`.  With `triangle_cod_sum_ge` this gives the 3/2 bound
(`triangles_ge_of_minTriangle`).

Evidence (`laplace_bound.py mintri`, `mintrisearch`): every one of 527 scan and anneal clusters
(`t = 2, 3, 4`) passes, minimum ratio exactly 1.  Annealing directly against
`2τ / (t² min_T S(T))` at `t = 2, 3` also bottoms out at exactly 1.  Equality holds on `K(t,t,2t)`
(`S = 4t`, `τ = 2t³`) and on `anti234`.  The heavy-part cluster `triW` that kills the averaged
version passes easily (`min S = 23`, `2τ/t² ≈ 52.6`).  The balanced sibling fails: `K(t,t,t)` gives
ratio `2/3`, and `(4,4,4)` at `t = 3` gives `0.99`.  So unbalance is used, as it must be, since
`τ < (3/2)t³` there.

Weakness: it is a statement about one extremal triangle, and no mechanism yet says why the
cheapest triangle sees few codegrees when `τ` is small.  The graphon form is not yet tested. -/
def MinTriangleConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∃ i j k, G.e01 i j = true ∧ G.e12 j k = true ∧ G.e20 k i = true ∧
      t ^ 2 * (G.cod01 i j + G.cod12 j k + G.cod20 k i) ≤ 2 * G.triangles

/-- `MinTriangleConjecture` gives `τ ≥ (3/2) t³`, via the telescoping lemma. -/
theorem triangles_ge_of_minTriangle (h : MinTriangleConjecture) (t a b c : ℕ) (G : Tri a b c)
    (ht : 0 < t) (hu : Unbalanced t a b c) (hG : G.IsCluster t) :
    3 * t ^ 3 ≤ 2 * G.triangles := by
  obtain ⟨i, j, k, h₀, h₁, h₂, hle⟩ := h t a b c G ht hu hG
  have hs := triangle_cod_sum_ge G hG i j k h₀ h₁ h₂
  calc 3 * t ^ 3 = t ^ 2 * (3 * t) := by ring
    _ ≤ t ^ 2 * (G.cod01 i j + G.cod12 j k + G.cod20 k i) := Nat.mul_le_mul_left _ hs
    _ ≤ 2 * G.triangles := hle

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- `Σ_T 1/S(T)` over triangles `T`, with `S(T) = Σ_{a∈T} τ(a)`. -/
noncomputable def harmSum : ℝ :=
  ∑ p : Fin a × Fin b × Fin c,
    if G.e01 p.1 p.2.1 && G.e12 p.2.1 p.2.2 && G.e20 p.2.2 p.1 then
      1 / ((G.cod01 p.1 p.2.1 + G.cod12 p.2.1 p.2.2 + G.cod20 p.2.2 p.1 : ℕ) : ℝ)
    else 0

end Tri

/-- **Harmonic-triangle conjecture** (believed).  Every unbalanced `t`-cluster has
`Σ_T 1/S(T) ≥ t²/2`.  It implies `MinTriangleConjecture` (`minTriangle_of_harmonic`).  On a
quasi-random one-class cluster, `τ(a) = τ/eᵢ` on class `i`, so `Σ_T 1/S(T) = 1/Σᵢ 1/eᵢ`, and the claim is
exactly `ClassLevelHelper` (proved via `DecoupledClassBound`).  So this is the `k = 1` proof's
statement, lifted to arbitrary graphs.

Evidence (`laplace_bound.py mintri --harm`, `mintrisearch --harm`, `continuous_spec.py K MODE
--harm`).  All 542 scan and anneal clusters pass, minimum exactly 1.  Annealing directly against
it at `t = 2, 3, 4` bottoms out at exactly 1.  The `k = 1, 2, 3` graphon minimum is `1` to `10⁻¹¹`
in both orientations.  That is where the averaged `TriCirculationBound` broke (4.26).  Equality
holds on `K(t,t,2t)` (`S = 4t`) and `anti234` (`S = 6`).  The balanced sibling fails, with
`K(t,t,t)` at `t²/3`. -/
def HarmonicTriangleConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (t : ℝ) ^ 2 ≤ 2 * G.harmSum

/-- Averaging (believed).  `Σ_T 1/S(T) ≤ τ / min_T S(T)`, so `t²/2 ≤ Σ_T 1/S(T)` gives a
triangle with `t² S(T) ≤ 2τ`.  `harmSum > 0` forces a triangle to exist. -/
theorem minTriangle_of_harmonic (h : HarmonicTriangleConjecture) : MinTriangleConjecture := by
  sorry

/-- Every vertex of the part *before* a strict largest part lies in a triangle (refuted by
`not_preLargestInTriangle`).  This is the shape `V₁` largest, `V₀` the part before it. -/
def PreLargestInTriangle : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t → a < b → c < b →
    ∀ i : Fin a, ∃ j k, G.e01 i j = true ∧ G.e12 j k = true ∧ G.e20 k i = true

/-- Sink witness, `t = 2`, sizes `(6, 7, 4)`.  `V₁ = Y₀ ∪ Y₁` with `Y₀ = {0..4}` sinks (no arcs to `V₂`)
and `Y₁ = {5, 6}`.  `V₀ = {x₀} ∪ X₁`, where `x₀ = 0` points only into `Y₀`.  `V₂ → V₀` is complete
and `Y₁ → V₂` is complete.  `x₀` meets its degree bound (`5 + 4 ≥ 7 + 2`) and lies in no triangle.
`τ = 40`.  HarmonicTriangle and MinTriangle both pass with ratio `1.82`.  It is the integer form of
the `k = 2` graphon minimiser of `continuous_spec.py --local`. -/
def locW : Tri 6 7 4 where
  e01 i j := decide (1 ≤ i.val) || decide (j.val ≤ 4)
  e12 j _ := decide (5 ≤ j.val)
  e20 _ _ := true

theorem locW_facts : locW.IsCluster 2 ∧ Unbalanced 2 6 7 4 ∧ locW.triangles = 40 ∧
    ∀ j k, ¬ (locW.e01 0 j = true ∧ locW.e12 j k = true ∧ locW.e20 k 0 = true) := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_⟩ <;> decide

theorem not_preLargestInTriangle : ¬ PreLargestInTriangle := by
  intro h
  obtain ⟨j, k, hjk⟩ := h 2 6 7 4 locW (by norm_num) locW_facts.2.1 locW_facts.1 (by norm_num)
    (by norm_num) 0
  exact locW_facts.2.2.2 j k hjk

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- `h(i) = Σ_{T ∋ i} 1/S(T)` for a vertex `i ∈ V₀`, in `ℚ` so that witnesses evaluate. -/
def vharm0 (i : Fin a) : ℚ :=
  ∑ p : Fin b × Fin c,
    if G.e01 i p.1 && G.e12 p.1 p.2 && G.e20 p.2 i then
      1 / ((G.cod01 i p.1 + G.cod12 p.1 p.2 + G.cod20 p.2 i : ℕ) : ℚ)
    else 0

/-- `m₀`: vertices of `V₀` that lie in some triangle. -/
def live0 : ℕ := (Finset.univ.filter fun i => 0 < G.vharm0 i).card

end Tri

/-- **Per-vertex harmonic bound, triangle-free vertices exempt** (refuted by `not_liveLocalV0`).
With `V₁` the strict largest part, every `i ∈ V₀` in a triangle has `m₀ · h(i) ≥ t²/2`.  Summing
over `V₀` would give `HarmonicTriangleConjecture`. -/
def LiveLocalV0 : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t → a < b → c < b →
    ∀ i : Fin a, 0 < G.vharm0 i → ((t : ℚ) ^ 2 / 2 ≤ G.live0 * G.vharm0 i)

/-- `locW` at `t = 3`, with one extra arc.  Sizes `(9, 10, 6)`: `V₁ = Y₀ ∪ Y₁` with `Y₀ = {0..6}` sinks
and `Y₁ = {7, 8, 9}`.  `x₀ = 0 ∈ V₀` points into `Y₀` and to `y* = 7`.  `x₀` lies in 6 triangles,
each with `S = 6 + 9 + 1 = 16`, so `h(x₀) = 3/8` and `m₀ h = 27/8 < 9/2`.  It also kills the
graphon form (`continuous_spec.py --local --live` drives the value to about `10⁻⁸`).  HarmonicTriangle
(1.93) and MinTriangle (2.08) both pass. -/
def liveW : Tri 9 10 6 where
  e01 i j := decide (1 ≤ i.val) || decide (j.val ≤ 7)
  e12 j _ := decide (7 ≤ j.val)
  e20 _ _ := true

theorem liveW_facts : liveW.IsCluster 3 ∧ Unbalanced 3 9 10 6 ∧ liveW.vharm0 0 = 3 / 8 ∧
    liveW.live0 = 9 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_⟩ <;> native_decide

theorem not_liveLocalV0 : ¬ LiveLocalV0 := by
  intro h
  have := h 3 9 10 6 liveW (by norm_num) liveW_facts.2.1 liveW_facts.1 (by norm_num) (by norm_num)
    0 (by rw [liveW_facts.2.2.1]; norm_num)
  rw [liveW_facts.2.2.1, liveW_facts.2.2.2] at this
  norm_num at this

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- `Σ_T 1/U(T)` with the degree surrogate `U(T) = Σ_{u→v ∈ T} min(in(u), out(v)) ≥ S(T)`
(since `τ(u → v) ≤ min(in(u), out(v))`). -/
def degHarm : ℚ :=
  ∑ p : Fin a × Fin b × Fin c,
    if G.e01 p.1 p.2.1 && G.e12 p.2.1 p.2.2 && G.e20 p.2.2 p.1 then
      1 / ((min (G.in0 p.1) (G.out1 p.2.1) + min (G.in1 p.2.1) (G.out2 p.2.2) +
        min (G.in2 p.2.2) (G.out0 p.1) : ℕ) : ℚ)
    else 0

end Tri

/-- **Degree-surrogate harmonic bound** (refuted by `not_degHarmonic`).  It is
`HarmonicTriangleConjecture` with each codegree replaced by its degree upper bound.  That would leave a
degree-weighted triangle count, closer to the `k = 1` proof.  The cruder in-sum and out-sum
surrogates fail worse on the scans (0.857 and 0.625). -/
def DegHarmonic : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (t : ℚ) ^ 2 ≤ 2 * G.degHarm

/-- Scan cluster at `t = 2`, sizes `(3, 5, 4)`.  `V₀ → V₁` is complete.  `V₁ → V₂` has rows
`1011, 1011, 1110, 1011, 1110`.  `V₂ → V₀` has rows `000, 111, 000, 111`, i.e. two sinks.  It has
`degHarm = 111/56 < 2`, while HarmonicTriangle passes. -/
def degW : Tri 3 5 4 where
  e01 _ _ := true
  e12 j k := ![![true, false, true, true], ![true, false, true, true], ![true, true, true, false],
    ![true, false, true, true], ![true, true, true, false]] j k
  e20 k _ := decide (k.val % 2 = 1)

theorem degW_facts : degW.IsCluster 2 ∧ Unbalanced 2 3 5 4 ∧ degW.degHarm = 111 / 56 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_⟩ <;> native_decide

theorem not_degHarmonic : ¬ DegHarmonic := by
  intro h
  have := h 2 3 5 4 degW (by norm_num) degW_facts.2.1 degW_facts.1
  rw [degW_facts.2.2] at this
  norm_num at this

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Is `p = (i, j, k)` a triangle? -/
def isTri (p : Fin a × Fin b × Fin c) : Bool := G.e01 p.1 p.2.1 && G.e12 p.2.1 p.2.2 && G.e20 p.2.2 p.1

/-- `S(T)` for the triangle `p`. -/
def triS (p : Fin a × Fin b × Fin c) : ℕ := G.cod01 p.1 p.2.1 + G.cod12 p.2.1 p.2.2 + G.cod20 p.2.2 p.1

/-- Triangles at a vertex: `τ(i)`, `τ(j)`, `τ(k)`. -/
def vtri0 (i : Fin a) : ℕ := (Finset.univ.filter fun p => G.isTri p && decide (p.1 = i)).card
def vtri1 (j : Fin b) : ℕ := (Finset.univ.filter fun p => G.isTri p && decide (p.2.1 = j)).card
def vtri2 (k : Fin c) : ℕ := (Finset.univ.filter fun p => G.isTri p && decide (p.2.2 = k)).card

/-- `Σ_{T ∋ u} S(T)`. -/
def vsumS0 (i : Fin a) : ℕ := ∑ p ∈ Finset.univ.filter (fun p => G.isTri p && decide (p.1 = i)), G.triS p
def vsumS1 (j : Fin b) : ℕ := ∑ p ∈ Finset.univ.filter (fun p => G.isTri p && decide (p.2.1 = j)), G.triS p
def vsumS2 (k : Fin c) : ℕ := ∑ p ∈ Finset.univ.filter (fun p => G.isTri p && decide (p.2.2 = k)), G.triS p

/-- The 2-local lower bound `L(u) ≤ τ`: the max of `R(u)` (codegrees of the link arcs opposite `u`),
`Σ_{v ∈ N⁺(u)} τ(v)` and `Σ_{w ∈ N⁻(u)} τ(w)`.  Each counts distinct triangles: one per opposite
arc, or one per vertex of a single part. -/
def loc0 (i : Fin a) : ℕ :=
  max (∑ p ∈ Finset.univ.filter (fun p => G.isTri p && decide (p.1 = i)), G.cod12 p.2.1 p.2.2)
    (max (∑ j ∈ Finset.univ.filter (fun j => G.e01 i j), G.vtri1 j)
      (∑ k ∈ Finset.univ.filter (fun k => G.e20 k i), G.vtri2 k))
def loc1 (j : Fin b) : ℕ :=
  max (∑ p ∈ Finset.univ.filter (fun p => G.isTri p && decide (p.2.1 = j)), G.cod20 p.2.2 p.1)
    (max (∑ k ∈ Finset.univ.filter (fun k => G.e12 j k), G.vtri2 k)
      (∑ i ∈ Finset.univ.filter (fun i => G.e01 i j), G.vtri0 i))
def loc2 (k : Fin c) : ℕ :=
  max (∑ p ∈ Finset.univ.filter (fun p => G.isTri p && decide (p.2.2 = k)), G.cod01 p.1 p.2.1)
    (max (∑ i ∈ Finset.univ.filter (fun i => G.e20 k i), G.vtri0 i)
      (∑ j ∈ Finset.univ.filter (fun j => G.e12 j k), G.vtri1 j))

end Tri

/-- **2-local vertex averaging** (believed).  Every unbalanced `t`-cluster has a vertex `u`
in a triangle with `t² Σ_{T∋u} S(T) ≤ 2 L(u) τ(u)`.  Every quantity lives within distance 2 of `u`.
It gives MinTriangle (`minTriangle_of_linkLocal`): `L(u) ≤ τ`, so the triangles at `u` average
`S ≤ 2τ/t²`.

Evidence (`laplace_bound.py mintri --link`, `mintrisearch --link`, `continuous_spec.py K MODE --link`).
All 936 scan and anneal clusters pass, and anneals at `t = 2, 3, 4` bottom out at exactly 1.  The
`k = 2, 3` graphons give exactly 1, with minimisers on both the `K(1,1,2)` and anti `(1, 3/2, 2)`
families.  The purely link-local `L = R(u)` fails (0.857), and so does the every-vertex form on
the part before the largest (`not_linkPreV0`).  Open: which vertex to choose. -/
def LinkLocalConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (∃ i, 0 < G.vtri0 i ∧ t ^ 2 * G.vsumS0 i ≤ 2 * G.loc0 i * G.vtri0 i) ∨
    (∃ j, 0 < G.vtri1 j ∧ t ^ 2 * G.vsumS1 j ≤ 2 * G.loc1 j * G.vtri1 j) ∨
    (∃ k, 0 < G.vtri2 k ∧ t ^ 2 * G.vsumS2 k ≤ 2 * G.loc2 k * G.vtri2 k)

/-- Averaging (believed).  `L(u) ≤ τ` because each of its three sums counts distinct triangles.
Then `Σ_{T∋u} S(T) ≤ (2τ/t²) τ(u)`, so some triangle at `u` has `t² S(T) ≤ 2τ`. -/
theorem minTriangle_of_linkLocal (h : LinkLocalConjecture) : MinTriangleConjecture := by
  sorry

/-- The every-vertex form on the part before the largest (refuted by `not_linkPreV0`).  With `V₁` the
strict largest part, every `i ∈ V₀` in a triangle has `t² Σ_{T∋i} S(T) ≤ 2 L(i) τ(i)`.  It held on
all 936 finite clusters. -/
def LinkPreV0 : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t → a < b → c < b →
    ∀ i, 0 < G.vtri0 i → t ^ 2 * G.vsumS0 i ≤ 2 * G.loc0 i * G.vtri0 i

/-- Private-gadget witness, `t = 3`, sizes `(6, 11, 10)`.  `V₀ = {x*} ∪ X`, `V₁ = Y* ∪ Y` (`|Y*| = 7`,
`|Y| = 4`), `V₂ = Z* ∪ Z` (`|Z*| = 7`, `|Z| = 3`).  The arcs are: `x* → Y*` only, `Y* → Z*` only, and
`Z* → x*` only; `X → V₁`, `Y → V₂` and `Z → X` complete.  Every triangle at `x*` is private, so
`L(x*) = τ(x*) = 49` and `S = 7 + 1 + 7 = 15`.  `9 · 735 > 2 · 49 · 49`, ratio `98/135`.
`LinkLocalConjecture` (2.02), HarmonicTriangle (1.84) and MinTriangle (2.02) pass. -/
def gadW : Tri 6 11 10 where
  e01 i j := decide (1 ≤ i.val) || decide (j.val ≤ 6)
  e12 j k := decide (7 ≤ j.val) || decide (k.val ≤ 6)
  e20 k i := decide (k.val ≤ 6) == decide (i.val = 0)

theorem gadW_facts : gadW.IsCluster 3 ∧ Unbalanced 3 6 11 10 ∧ gadW.vtri0 0 = 49 ∧
    gadW.vsumS0 0 = 735 ∧ gadW.loc0 0 = 49 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_, ?_⟩ <;> native_decide

theorem not_linkPreV0 : ¬ LinkPreV0 := by
  intro h
  have := h 3 6 11 10 gadW (by norm_num) gadW_facts.2.1 gadW_facts.1 (by norm_num) (by norm_num) 0
    (by rw [gadW_facts.2.2.1]; norm_num)
  rw [gadW_facts.2.2.1, gadW_facts.2.2.2.1, gadW_facts.2.2.2.2] at this
  norm_num at this

/-- Vertex rule for `LinkLocalConjecture`: on the part before the strict largest, a vertex maximising
`L` works.  It passes all 949 finite clusters, `gadW` included. -/
def LinkMaxLRuleV0 : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t → a < b → c < b →
    ∀ i₀, (∀ i, G.loc0 i ≤ G.loc0 i₀) → 0 < G.vtri0 i₀ ∧ t ^ 2 * G.vsumS0 i₀ ≤ 2 * G.loc0 i₀ * G.vtri0 i₀

/-- **The max-`L` rule fails** (believed; no finite witness yet).  Graphon minimisers
(`continuous_spec.py K MODE --link --maxl`) reach `0.718` (`k = 2`, dir, seed 1) and `0.477` (`k = 3`).
Some also reach `0`, where the maximiser lies in no triangle.  A quasi-random blow-up converges to the
graphon ratio, so large-`t` clusters break the rule.  The mechanism is a class adjacent to a whole part
(`L = τ`) whose own triangles have large `S`.  Proving it needs an explicit integer blow-up of
the `k = 2` minimiser. -/
theorem not_linkMaxLRuleV0 : ¬ LinkMaxLRuleV0 := by
  sorry

/-- **Vertex rule: a vertex of a min-`S` triangle** (believed; the same bet as
`LinkLocalConjecture`, now with the vertex named).  Every triangle `p` that minimises `S` has a vertex `u`
with `t² Σ_{T∋u} S(T) ≤ 2 L(u) τ(u)`.

Evidence (`laplace_bound.py mintri --link --mins`, `mintrisearch --link --mins`,
`continuous_spec.py K MODE --link --mins`):
* 432 scan clusters (`runs/link_t234`, `mintri_*`, `harm_t234`, `local_t234`, `tri_t34`, `spec_t3/t4`) and
  30 anneals at `t = 2, 3` (`runs/linkmins_t23.jsonl`) all pass, bottoming out at exactly 1.
* `gadW` passes (2.02).  Its min-`S` triangle sits in the core, away from the private gadget.
* `k = 2, 3` graphons, both orientations, give exactly 1 (`runs/cont_linkmins.jsonl`).  The
  restriction is strict on 122 of 300 random `k = 2` points.

Minimality only gives `Σ_{T∋u} S(T) ≥ τ(u) S*` at every `u`.  That is the wrong direction for a
contradiction, so the rule has no proof route of its own: it only locates the vertex. -/
def LinkMinSRule : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∀ p, G.isTri p = true → (∀ q, G.isTri q = true → G.triS p ≤ G.triS q) →
      t ^ 2 * G.vsumS0 p.1 ≤ 2 * G.loc0 p.1 * G.vtri0 p.1 ∨
      t ^ 2 * G.vsumS1 p.2.1 ≤ 2 * G.loc1 p.2.1 * G.vtri1 p.2.1 ∨
      t ^ 2 * G.vsumS2 p.2.2 ≤ 2 * G.loc2 p.2.2 * G.vtri2 p.2.2

/-- The rule gives `LinkLocalConjecture` (believed).  An unbalanced cluster has a triangle, by
the telescoping `triangle_cod_sum_ge` route: an arc with positive codegree exists.  Take one minimising
`S`; its vertices each lie in that triangle, so `τ(u) > 0`. -/
theorem linkLocal_of_minSRule (h : LinkMinSRule) : LinkLocalConjecture := by
  sorry

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- `harmSum` over `ℚ`, for `native_decide` witnesses. -/
def harmQ : ℚ :=
  ∑ p : Fin a × Fin b × Fin c,
    if G.isTri p then 1 / ((G.triS p : ℕ) : ℚ) else 0

/-- Live arcs (arcs in some triangle) per part pair. -/
def liveE0 : ℕ := (Finset.univ.filter fun p : Fin a × Fin b => decide (0 < G.cod01 p.1 p.2)).card
def liveE1 : ℕ := (Finset.univ.filter fun p : Fin b × Fin c => decide (0 < G.cod12 p.1 p.2)).card
def liveE2 : ℕ := (Finset.univ.filter fun p : Fin c × Fin a => decide (0 < G.cod20 p.1 p.2)).card

end Tri

/-- **Edge-count route to HarmonicTriangle** (refuted by `not_harmonicLiveEdge`).  At `k = 1` the
harmonic sum is exactly `1 / Σᵢ 1/eᵢ`, and `DecoupledClassBound` bounds `Σ 1/eᵢ` from degrees alone.
The general lift would be `Σ_T 1/S(T) ≥ 1 / Σᵢ 1/eᵢ`.  It is false with all arcs: padding
`K(t,t,2t)` with triangle-free arcs raises every `eᵢ` and leaves the sum fixed.  So take `eᵢ` to be
the live arcs, those in some triangle.  Even then it fails.

A likely reason (not checked on `liveEW`): `W ↦ 1/Σ 1/Wᵢ` is concave and 1-homogeneous, hence
superadditive, so pooling blocks with different orientations overstates the bound.  A proof
of HarmonicTriangle must localise below the part-pair level. -/
def HarmonicLiveEdge : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    1 ≤ G.harmQ * (1 / (G.liveE0 : ℚ) + 1 / (G.liveE1 : ℚ) + 1 / (G.liveE2 : ℚ))

/-- Witness, `t = 2`, sizes `(6, 4, 5)` (from `runs/psi5mean_t2.jsonl`, the worst of the 973 run clusters).  27 triangles, `harmQ = 9287/2520`, live arcs `(12, 16, 17)`, product
`1550929/2056320 ≈ 0.754`.  HarmonicTriangle itself passes (ratio 1.84). -/
def liveEW : Tri 6 4 5 where
  e01 := ![![true, false, false, true], ![false, false, false, true], ![false, false, true, true],
    ![false, false, false, true], ![false, true, true, true], ![true, true, true, true]]
  e12 := ![![true, true, true, true, true], ![true, true, true, true, true],
    ![true, true, true, true, true], ![false, false, true, false, false]]
  e20 := ![![true, true, true, true, true, false], ![true, true, true, true, false, true],
    ![true, true, true, true, false, true], ![true, true, true, true, true, false],
    ![true, true, true, true, true, false]]

theorem liveEW_facts : liveEW.IsCluster 2 ∧ Unbalanced 2 6 4 5 ∧ liveEW.harmQ = 9287 / 2520 ∧
    liveEW.liveE0 = 12 ∧ liveEW.liveE1 = 16 ∧ liveEW.liveE2 = 17 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_, ?_, ?_⟩ <;> native_decide

theorem not_harmonicLiveEdge : ¬ HarmonicLiveEdge := by
  intro h
  have := h 2 6 4 5 liveEW (by norm_num) liveEW_facts.2.1 liveEW_facts.1
  obtain ⟨_, _, h1, h2, h3, h4⟩ := liveEW_facts
  rw [h1, h2, h3, h4] at this
  norm_num at this

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- All arcs per part pair. -/
def allE0 : ℕ := (Finset.univ.filter fun p : Fin a × Fin b => G.e01 p.1 p.2).card
def allE1 : ℕ := (Finset.univ.filter fun p : Fin b × Fin c => G.e12 p.1 p.2).card
def allE2 : ℕ := (Finset.univ.filter fun p : Fin c × Fin a => G.e20 p.1 p.2).card

end Tri

/-- **Averaged form of the edge-count route** (refuted by `not_avgTriangle`).  `τ/eᵢ` is the average
codegree over all arcs of pair `i`, and the degree bound behind `DecoupledClassBound` gives
`Σ 1/eᵢ ≤ 2/t²`.  So a triangle with `S(T) ≤ Σᵢ τ/eᵢ` would give MinTriangle.  It fails because
triangle-free arcs dilute the averages.  On the 973 run clusters the worst ratio is `0.52`, at `t = 2`,
`(6, 6, 4)`. -/
def AvgTriangle : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∃ p, G.isTri p = true ∧
      (G.triS p : ℚ) ≤ G.triangles * (1 / (G.allE0 : ℚ) + 1 / (G.allE1 : ℚ) + 1 / (G.allE2 : ℚ))

/-- On `liveEW`: arcs `(13, 16, 25)`, `τ = 27`, every triangle has `S ≥ 6`.  The ratio is
`27 (1/13 + 1/16 + 1/25) / 6 = 8397/10400 ≈ 0.81`. -/
theorem liveEW_avg_facts : liveEW.allE0 = 13 ∧ liveEW.allE1 = 16 ∧ liveEW.allE2 = 25 ∧
    liveEW.triangles = 27 ∧ ∀ p, liveEW.isTri p = true → 6 ≤ liveEW.triS p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

theorem not_avgTriangle : ¬ AvgTriangle := by
  intro h
  obtain ⟨p, hp, hS⟩ := h 2 6 4 5 liveEW (by norm_num) liveEW_facts.2.1 liveEW_facts.1
  obtain ⟨h0, h1, h2, h3, h4⟩ := liveEW_avg_facts
  have h6 : (6 : ℚ) ≤ liveEW.triS p := by exact_mod_cast h4 p hp
  rw [h0, h1, h2, h3] at hS
  norm_num at hS
  linarith

/-! ### Class graphons with two classes per part (`t = 1` scale)

`w i x` is the weight of class `x` of part `i`.  `A i x y ∈ [0, 1]` is the arc density from class `x`
of part `i` to class `y` of part `i + 1`. -/

namespace K2

/-- Codegree of an arc from class `x` of part `i` to class `y` of part `i + 1`. -/
noncomputable def cod (w : Fin 3 → Fin 2 → ℝ) (A : Fin 3 → Fin 2 → Fin 2 → ℝ) (i : Fin 3) (x y : Fin 2) : ℝ :=
  ∑ z, w (i + 2) z * A (i + 1) y z * A (i + 2) z x

/-- The harmonic functional `Σ_T 1/S(T)` (HarmonicTriangle at `t = 1` reads `harm ≥ 1/2`). -/
noncomputable def harm (w : Fin 3 → Fin 2 → ℝ) (A : Fin 3 → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, w 0 x * w 1 y * w 2 z * A 0 x y * A 1 y z * A 2 z x /
    (cod w A 0 x y + cod w A 1 y z + cod w A 2 z x)

/-- Merge part `p`: both of its classes take the weight-averaged row and column.  This is a blow-up
of the one-class merge, so `harm` sees the merged graphon. -/
noncomputable def merge (w : Fin 3 → Fin 2 → ℝ) (A : Fin 3 → Fin 2 → Fin 2 → ℝ) (p : Fin 3) :
    Fin 3 → Fin 2 → Fin 2 → ℝ := fun i x y =>
  if i = p then (∑ x', w p x' * A p x' y) / ∑ x', w p x'
  else if i + 1 = p then (∑ y', A i x y' * w p y') / ∑ y', w p y'
  else A i x y

/-- The `t = 1` cluster conditions: unbalance, and degree `≥ n_{i+1} + 1` for every class. -/
def IsCluster (w : Fin 3 → Fin 2 → ℝ) (A : Fin 3 → Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i x, 0 < w i x) ∧ (∀ i x y, 0 ≤ A i x y ∧ A i x y ≤ 1) ∧
  (∃ i j, (∑ x, w i x) + 1 ≤ ∑ x, w j x) ∧
  ∀ i x, (∑ y, w (i + 1) y) + 1 ≤ (∑ y, A i x y * w (i + 1) y) + ∑ z, A (i + 2) z x * w (i + 2) z

end K2

/-- **Class-merging symmetrisation** (refuted by `not_mergeMonotoneK2`).  Merging keeps the part sizes
and the degree constraints, which are linear in a class's row.  So if some part's merge never raised
`harm`, induction would reduce every `k = 2` graphon to `ClassLevelHelper`.  Unconstrained it fails
badly: merging a pure-source class with a pure-sink class creates triangles, ratio `10⁻⁴`.  Under
the cluster constraints it fails too. -/
def MergeMonotoneK2 : Prop :=
  ∀ (w : Fin 3 → Fin 2 → ℝ) (A : Fin 3 → Fin 2 → Fin 2 → ℝ), K2.IsCluster w A →
    ∃ p, K2.harm w (K2.merge w A p) ≤ K2.harm w A

/-- Counterexample (believed; exact rational arithmetic in `scripts/bes-triangles/merge_graphon.py`, test
`test_merge_graphon_known_answers_and_counterexample`).  Weights `(39/10, 31/10)`, `(13/5, 19/10)`,
`(3, 13/5)`.  Densities `A₀ = [[1, 1/50], [0, 3/4]]`, `A₁ = [[1, 0], [1, 1]]`, `A₂ = [[1/6, 1], [1, 1]]`.
It is a cluster with `2·harm ≈ 8.10`, and every merged graphon is still a cluster.  The ratios
`harm / harm(merge p)` are `0.749`, `0.758` and `0.686`.  The witness sits far from the tight set.  A weak form, "merging never takes `harm` from above `1/2` to
below it", is no help: it is the `k = 2` target restated. -/
theorem not_mergeMonotoneK2 : ¬ MergeMonotoneK2 := by
  sorry

/-- The decoupled per-pair arc bound `Lᵢ = max(t·n_{i+1}, nᵢ(n_{i+1} + t − n_{i+2}))` (over `ℚ`).
Every cluster has `eᵢ ≥ Lᵢ`, and `DecoupledClassBound` (scaled by `t`) is `Σ 1/Lᵢ ≤ 2/t²`. -/
def decL (t x y z : ℕ) : ℚ := max ((t : ℚ) * y) ((x : ℚ) * ((y : ℚ) + t - z))

/-- **Instance-constant form of MinTriangle** (refuted by `not_sumDecoupledTriangle`).  Some triangle
has `S(T) ≤ τ Σᵢ 1/Lᵢ`.  The `Lᵢ` depend only on part sizes, so padding cannot inflate them as it did
for `AvgTriangle`.  With `Σ 1/Lᵢ ≤ 2/t²` this gives MinTriangle, and the per-arc form
`τ(aᵢ) Lᵢ ≤ τ` implies it.  It fails: the decoupled bound's slack does not pass to the triangles.  On
the 970 run clusters the sum form bottoms out at `19/28` and the per-arc form at `0.2`. -/
def SumDecoupledTriangle : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∃ p, G.isTri p = true ∧
      (G.triS p : ℚ) ≤ G.triangles * (1 / decL t a b c + 1 / decL t b c a + 1 / decL t c a b)

/-- Witness, `t = 2`, sizes `(4, 6, 6)` (from `runs/`).  `L = (12, 24, 8)`, so `Σ 1/L = 1/4` and
`t² Σ 1/L / 2 = 1/2`: the decoupled bound is at half strength.  `τ = 19`, every triangle has
`S ≥ 7 > 19/4`.  MinTriangle passes (`2τ/t² = 19/2 ≥ 7`). -/
def decW : Tri 4 6 6 where
  e01 := ![![true, true, true, true, true, true], ![true, true, true, true, true, true], ![true, true, true, false, true, true], ![true, true, true, true, true, true]]
  e12 := ![![true, true, false, true, true, false], ![true, true, false, true, true, false], ![true, true, false, true, true, false], ![true, true, true, true, false, true], ![true, true, true, true, true, true], ![true, true, false, true, true, false]]
  e20 := ![![false, false, false, false], ![false, false, false, false], ![true, true, true, true], ![false, false, false, false], ![false, false, true, false], ![true, true, true, true]]

theorem decW_facts : decW.IsCluster 2 ∧ Unbalanced 2 4 6 6 ∧ decW.triangles = 19 ∧
    ∀ p, decW.isTri p = true → 7 ≤ decW.triS p := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_⟩ <;> native_decide

theorem not_sumDecoupledTriangle : ¬ SumDecoupledTriangle := by
  intro h
  obtain ⟨p, hp, hS⟩ := h 2 4 6 6 decW (by norm_num) decW_facts.2.1 decW_facts.1
  have h7 : (7 : ℚ) ≤ decW.triS p := by exact_mod_cast decW_facts.2.2.2 p hp
  rw [decW_facts.2.2.1] at hS
  simp only [decL] at hS
  norm_num at hS
  linarith

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Arc-averaged `S` on pair `0 → 1`: pick a live arc uniformly, then a uniform triangle through it.
`E S = (1/ℓ₀) Σ_{a live} (Σ_{T∋a} S(T)) / τ(a)`. -/
def arcAvg0 : ℚ :=
  (∑ p : Fin a × Fin b, if 0 < G.cod01 p.1 p.2 then
      (∑ k : Fin c, if G.isTri (p.1, p.2, k) then (G.triS (p.1, p.2, k) : ℚ) else 0) / G.cod01 p.1 p.2
    else 0) / G.liveE0
def arcAvg1 : ℚ :=
  (∑ p : Fin b × Fin c, if 0 < G.cod12 p.1 p.2 then
      (∑ i : Fin a, if G.isTri (i, p.1, p.2) then (G.triS (i, p.1, p.2) : ℚ) else 0) / G.cod12 p.1 p.2
    else 0) / G.liveE1
def arcAvg2 : ℚ :=
  (∑ p : Fin c × Fin a, if 0 < G.cod20 p.1 p.2 then
      (∑ j : Fin b, if G.isTri (p.2, j, p.1) then (G.triS (p.2, j, p.1) : ℚ) else 0) / G.cod20 p.1 p.2
    else 0) / G.liveE2

end Tri

/-- **Arc-averaged MinTriangle on the smallest part** (refuted by `not_arcAvgSmallest`).  Let `Vᵢ` be a smallest part
(with ties, some smallest part works).  Pick a live arc `Vᵢ → Vᵢ₊₁` uniformly, then a uniform
triangle through it.  Then `t² E[S] ≤ 2τ`.  It gives MinTriangle (`minTriangle_of_arcAvgSmallest`).

This is the certificate read off the tight set.  Both extremal families have all triangles
equivalent, so the proof must average.  Uniform averaging dies on `triW`, and so does every
fixed-part arc or vertex average.  There `V₁` is the smallest part, and its arc average gives 1.718.

Evidence:
* All 970 run clusters and 20 anneals at `t = 2, 3, 4` (`laplace_bound.py mintrisearch --aavg
  --avgmin`, `runs/avg_t234.jsonl`) bottom out at exactly 1.
* `triW` (1.718), `gadW` (1.896), `locW` (1.818) and `liveW` (1.94) all pass.
* `k = 2, 3` graphons, both orientations (`continuous_spec.py K MODE --aavg --avgmin`,
  `runs/cont_avg.jsonl`), give exactly 1.
* The vertex-averaged sibling dies on a near-tie for smallest part (`VertexAvgSmallest`, 0.939).

It dies at larger `t` (`sprW`): averaging over *live* arcs is fragile.  A vertex `z′` with `Vᵢ₊₁ → z′ → Vᵢ`
complete keeps every cluster condition, and it makes every arc of pair `i` live with large `S`.
The graphon search found it first (`k = 4`: a `V₂` class of weight `4·10⁻⁴`, ratio 0.20). -/
def ArcAvgSmallest : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (a ≤ b ∧ a ≤ c ∧ (t : ℚ) ^ 2 * G.arcAvg0 ≤ 2 * G.triangles) ∨
    (b ≤ a ∧ b ≤ c ∧ (t : ℚ) ^ 2 * G.arcAvg1 ≤ 2 * G.triangles) ∨
    (c ≤ a ∧ c ≤ b ∧ (t : ℚ) ^ 2 * G.arcAvg2 ≤ 2 * G.triangles)

/-- Averaging (believed).  The cluster has a triangle, so the chosen pair has a live arc, and
`E[S]` is an average of `S(T)` over triangles.  Some triangle has `S(T) ≤ E[S] ≤ 2τ/t²`. -/
theorem minTriangle_of_arcAvgSmallest (h : ArcAvgSmallest) : MinTriangleConjecture := by
  sorry

/-- The vertex-averaged sibling on the smallest part (believed refuted, `not_vertexAvgSmallest`).  Pick a
live vertex of a smallest part uniformly, then a uniform triangle at it; then `t² E[S] ≤ 2τ`.  Stated
with the per-vertex sums `vsumS`/`vtri`. -/
def VertexAvgSmallest : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (a ≤ b ∧ a ≤ c ∧ (t : ℚ) ^ 2 * ((∑ i, if 0 < G.vtri0 i then (G.vsumS0 i : ℚ) / G.vtri0 i else 0) /
        (Finset.univ.filter fun i => 0 < G.vtri0 i).card) ≤ 2 * G.triangles) ∨
    (b ≤ a ∧ b ≤ c ∧ (t : ℚ) ^ 2 * ((∑ j, if 0 < G.vtri1 j then (G.vsumS1 j : ℚ) / G.vtri1 j else 0) /
        (Finset.univ.filter fun j => 0 < G.vtri1 j).card) ≤ 2 * G.triangles) ∨
    (c ≤ a ∧ c ≤ b ∧ (t : ℚ) ^ 2 * ((∑ k, if 0 < G.vtri2 k then (G.vsumS2 k : ℚ) / G.vtri2 k else 0) /
        (Finset.univ.filter fun k => 0 < G.vtri2 k).card) ≤ 2 * G.triangles)

/-- **The vertex average fails on the smallest part** (believed; graphon only, no finite witness).
A `k = 2` anti-orientation minimiser (`runs/cont_avg.jsonl`, seed 1) reaches `0.939`.  Its part sizes are
`(3.99, 1.948, 1.949)`, a near-tie between the two small parts, with a `0.005` class in `V₂`.  The arc
average on the same part survives (`ArcAvgSmallest`).  The best-part vertex average also survives
(graphon minimum 1). -/
theorem not_vertexAvgSmallest : ¬ VertexAvgSmallest := by
  sorry

/-- Sprinkle witness, `t = 8`, sizes `(16, 72, 17)`.  `V₀ = X` (16) is complete to `V₁ = Y ∪ B`, with
`|Y| = 8` and `|B| = 64`.  `V₂ = Z ∪ P ∪ {z′}`, with `|Z| = |P| = 8`.  `Y → V₂` is complete and
`B → P ∪ {z′}`.  `Z → X` and `z′ → X` are complete, and `P → X` is empty.  Without `z′` this is a
padded `K(16, 8, 8)`, exact for MinTriangle.  With it the counts are:
* 1024 core triangles with `S = 9 + 16 + 8 = 33`;
* 128 through `Y` and `z′` with `S = 9 + 16 + 72 = 97`;
* 1024 through `B` and `z′` with `S = 1 + 16 + 72 = 89`.

So `τ = 2176`.  Arcs `X → Y` (128) average `361/9`, and arcs `X → B` (1024) give 89, so
`E[S] = 6769/81` and `t² E[S] = 433216/81 > 4352 = 2τ` (ratio 0.814).  MinTriangle (2.06), the
best-part arc and vertex averages (1.73) and HarmonicTriangle (1.37) all pass. -/
def sprW : Tri 16 72 17 where
  e01 _ _ := true
  e12 j k := decide (j.val < 8) || decide (8 ≤ k.val)
  e20 k _ := decide (k.val < 8) || decide (16 ≤ k.val)

theorem sprW_facts : sprW.IsCluster 8 ∧ Unbalanced 8 16 72 17 ∧ sprW.triangles = 2176 ∧
    sprW.arcAvg0 = 6769 / 81 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_⟩ <;> native_decide

theorem not_arcAvgSmallest : ¬ ArcAvgSmallest := by
  intro h
  rcases h 8 16 72 17 sprW (by norm_num) sprW_facts.2.1 sprW_facts.1 with ⟨-, -, h0⟩ | ⟨h1, -, -⟩ | ⟨h2, -, -⟩
  · rw [sprW_facts.2.2.1, sprW_facts.2.2.2] at h0; norm_num at h0
  · norm_num at h1
  · norm_num at h2

/-- **Best-part live-arc average** (believed).  Some pair `i` has the following property.  Pick a
live arc `Vᵢ → Vᵢ₊₁` uniformly, then a uniform triangle through it.  Then `t² E[S] ≤ 2τ`.  It gives
MinTriangle by averaging (`minTriangle_of_bestPartArcAvg`).

The part must be chosen per instance, and the alternatives die:
* the smallest part dies on the sprinkle `sprW` (`not_arcAvgSmallest`);
* pooling all live arcs dies on `sprW` (`124331/1611 = E[S]`, ratio 0.881);
* each fixed part dies on `triW`;
* the vertex analogue dies on graphons (`not_vertexAvgBest`).

Evidence:
* 970 run clusters and 20 anneals at `t = 2, 3, 4` (`runs/avg_t234.jsonl`) bottom out at exactly 1.
* `triW` (1.718), `sprW` (1.73) and the 2- and 3-way sprinkles of its base (≥ 1.49) pass.
* `k = 2, 3, 4` graphons, both orientations, 60 starts (`continuous_spec.py K MODE --aavg`,
  `runs/cont_avg.jsonl`), give exactly 1.

No proof route yet: the minimum over pairs is not an average, and the pooled average is false. -/
def BestPartArcAvg : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (t : ℚ) ^ 2 * G.arcAvg0 ≤ 2 * G.triangles ∨ (t : ℚ) ^ 2 * G.arcAvg1 ≤ 2 * G.triangles ∨
      (t : ℚ) ^ 2 * G.arcAvg2 ≤ 2 * G.triangles

/-- Averaging (believed), as in `minTriangle_of_arcAvgSmallest`: the chosen pair has a live arc
whenever `E[S] ≠ 0`, and some triangle has `S(T) ≤ E[S]`. -/
theorem minTriangle_of_bestPartArcAvg (h : BestPartArcAvg) : MinTriangleConjecture := by
  sorry

/-- The best-part live-vertex average: some part `i` has a uniform live vertex, then a uniform
triangle at it, with `t² E[S] ≤ 2τ`. -/
def VertexAvgBest : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (t : ℚ) ^ 2 * ((∑ i, if 0 < G.vtri0 i then (G.vsumS0 i : ℚ) / G.vtri0 i else 0) /
        (Finset.univ.filter fun i => 0 < G.vtri0 i).card) ≤ 2 * G.triangles ∨
    (t : ℚ) ^ 2 * ((∑ j, if 0 < G.vtri1 j then (G.vsumS1 j : ℚ) / G.vtri1 j else 0) /
        (Finset.univ.filter fun j => 0 < G.vtri1 j).card) ≤ 2 * G.triangles ∨
    (t : ℚ) ^ 2 * ((∑ k, if 0 < G.vtri2 k then (G.vsumS2 k : ℚ) / G.vtri2 k else 0) /
        (Finset.univ.filter fun k => 0 < G.vtri2 k).card) ≤ 2 * G.triangles

/-- **The best-part vertex average fails** (believed; graphon only, no finite witness).  Graphon
minimisers (`continuous_spec.py K MODE --vavg`) reach `0.507` (`k = 4`, dir, seed 5) and `0.622`
(`k = 3`).  The `k = 4` minimiser has the sprinkle shape: `V₀` is one class of weight 1.92, `V₁` is
24, and `V₂` has a light class of weight 0.035.  A vertex in a few high-`S` triangles counts as
fully as a vertex in many. -/
theorem not_vertexAvgBest : ¬ VertexAvgBest := by
  sorry

/-! ### The LP between HarmonicTriangle and MinTriangle -/

/-- A fractional arc-disjoint triangle packing: `y ≥ 0`, supported on triangles, with load at most
1 on every arc. -/
def Tri.IsPacking {a b c : ℕ} (G : Tri a b c) (y : Fin a × Fin b × Fin c → ℝ) : Prop :=
  (∀ p, 0 ≤ y p) ∧ (∀ p, G.isTri p = false → y p = 0) ∧
  (∀ i j, ∑ k, y (i, j, k) ≤ 1) ∧ (∀ j k, ∑ i, y (i, j, k) ≤ 1) ∧ (∀ k i, ∑ j, y (i, j, k) ≤ 1)

/-- **BudgetPacking** (believed).  Some packing has size at least `t²/2` and `S`-cost at most `τ`.
The constraint set is linear, so the claim has an LP dual certificate.  It says that every fractional
cover `w′ ≥ λ τ(·)` has `Σ w′ − 2λτ ≥ t²/2`.  At `λ = 0` that is the cover bound (`FracCoverT2` claims
`t²`).  At `w′ = τ(·)/S_min` it is MinTriangle.

Strength: `HarmonicTriangleConjecture` implies it (`budgetPacking_of_harmonic`, with `y = 1/S`), and it
implies `MinTriangleConjecture` (`minTriangle_of_budgetPacking`).

Evidence (`scripts/bes-triangles/tri_cover.py --budget`, `search`; `scripts/bes-triangles/budget_graphon.py`):
* 1010 run clusters and 20 anneals at `t = 2, 3, 4` (`runs/budget_t234.jsonl`) bottom out at exactly 1.
* `K(2,2,4)` and `anti234` are tight (value 2), while balanced `K(2,2,2)` fails (4/3).
* The witnesses pass: `triW` 1.88, `gadW` 2.02, `locW` 1.82, `liveW` 1.97, `sprW` 2.02, `liveEW` 2.07,
  `decW` 1.36.
* The `k = 1` graphon dual minimum is exactly 1/2, at `K(1,2,1)` with `λ = 1/4`. -/
def BudgetPacking : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∃ y, G.IsPacking y ∧ (∑ p, y p * (G.triS p : ℝ)) ≤ G.triangles ∧ (t : ℝ) ^ 2 / 2 ≤ ∑ p, y p

/-- Harmonic gives a budget packing (believed).  Take `y_T = 1/S(T)`.  Every arc `a ∈ T` has
`τ(a) ≤ S(T)`, so the load on `a` is `Σ_{T∋a} 1/S(T) ≤ τ(a)/τ(a) = 1`.  The cost is `Σ_T 1 = τ`, and
the size is `harmSum ≥ t²/2`. -/
theorem budgetPacking_of_harmonic (h : HarmonicTriangleConjecture) : BudgetPacking := by
  sorry

/-- A budget packing gives MinTriangle (believed).  `Σ y > 0`, and `Σ y_T S(T) ≤ τ`, so some
supported `T` has `S(T) ≤ τ / Σ y ≤ 2τ/t²`. -/
theorem minTriangle_of_budgetPacking (h : BudgetPacking) : MinTriangleConjecture := by
  sorry

/-- **Fractional cover bound** (believed).  Every fractional triangle cover of an unbalanced
`t`-cluster has weight at least `t²`.  By LP duality the fractional packing number is then also
`≥ t²`.  This is twice what HarmonicTriangle gives, and it is the `λ = 0` face of BudgetPacking's dual.

It is tight on both extremal families.  On `K(t,t,2t)` cover the `t × t` pair; on `anti234` cover
the four arcs `V₂ → V₀`.  All 1010 run clusters have `τ* ≥ t²`, with minimum exactly `t²`.  The
witnesses `triW` (1.14), `sprW` (1.25), `decW` (1.25) and `liveEW` (1.75) pass.  On its own it gives
only `τ ≥ t³` (a packing of size `t²` has cost `≤ 3τ`).  Its integer form `IntCoverT2` is proved by hand
(`partCover`, a vertex-deletion induction); whether that induction runs fractionally is open. -/
def FracCoverT2 : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∀ (w₀ : Fin a → Fin b → ℝ) (w₁ : Fin b → Fin c → ℝ) (w₂ : Fin c → Fin a → ℝ),
      (∀ i j, 0 ≤ w₀ i j) → (∀ j k, 0 ≤ w₁ j k) → (∀ k i, 0 ≤ w₂ k i) →
      (∀ p, G.isTri p = true → 1 ≤ w₀ p.1 p.2.1 + w₁ p.2.1 p.2.2 + w₂ p.2.2 p.1) →
      (t : ℝ) ^ 2 ≤ (∑ i, ∑ j, w₀ i j) + (∑ j, ∑ k, w₁ j k) + ∑ k, ∑ i, w₂ k i

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- The heaviest arc codegree of the triangle `p`. -/
def maxCod (p : Fin a × Fin b × Fin c) : ℕ :=
  max (max (G.cod01 p.1 p.2.1) (G.cod12 p.2.1 p.2.2)) (G.cod20 p.2.2 p.1)

/-- `Σ_T 1/max_{a∈T} τ(a)`: an explicit fractional packing.  The load on `a` is at most
`τ(a)/τ(a) = 1`. -/
def maxHarm : ℚ := ∑ p, if G.isTri p then 1 / (G.maxCod p : ℚ) else 0

/-- `Σ_T S(T)/max_{a∈T} τ(a)`, the cost of that packing. -/
def maxCost : ℚ := ∑ p, if G.isTri p then (G.triS p : ℚ) / G.maxCod p else 0

end Tri

/-- **MaxHarmonic** (believed).  `Σ_T 1/max_{a∈T} τ(a) ≥ t²`.  Assign each triangle to its
heaviest arc: the sum becomes `Σ_a f(a)`, where `f(a) ∈ [0, 1]` is the fraction of `a`'s triangles in
which `a` is heaviest.  So the claim is that there are `t²` arcs' worth of local maxima.

Proof at `k = 1` (quasi-random): the sum is `minᵢ eᵢ`, and `eᵢ ≥ t·n_{i+1} ≥ t²`.  The general
mechanism is open.  It implies `FracCoverT2` by weak LP duality (`fracCoverT2_of_maxHarmonic`).  It
is not enough for `3/2` on its own.

It is tight on `K(t,t,2t)` (max `2t`) and on the anti family (max `3t/2`).  Evidence:
* all 1024 run clusters and 20 anneals at `t = 2, 3, 4` (`tri_cover.py --maxharm`,
  `runs/maxharm_t234.jsonl`) bottom out at exactly 1;
* `k = 1–4` graphons, both orientations (`continuous_spec.py K MODE --maxharm`,
  `runs/cont_maxharm.jsonl`), give exactly 1;
* on `triW` (1.14), `sprW` (1.25) and `decW` (1.25) it equals the LP optimum `τ*/t²`, so the
  explicit packing is optimal there. -/
def MaxHarmonic : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t → (t : ℚ) ^ 2 ≤ G.maxHarm

/-- Weak duality (believed).  For any cover `w`, `Σ_a w_a ≥ Σ_a w_a·load(a) = Σ_T y_T w(T) ≥ Σ_T y_T`,
with `y = 1/max`. -/
theorem fracCoverT2_of_maxHarmonic (h : MaxHarmonic) : FracCoverT2 := by
  sorry

/-- **MaxBudget** (believed).  The `1/max`-weighted average of `S` is at most `2τ/t²`:
`t² Σ_T S/max ≤ 2τ Σ_T 1/max`.  It implies MinTriangle (`minTriangle_of_maxBudget`).  It is the
BudgetPacking LP evaluated at the explicit point `y = 1/max`, just as HarmonicTriangle is that LP at
`y = 1/S`.  Neither point is known to be easier to prove.

Evidence: all 1051 run clusters bottom out at exactly 1, and the witnesses pass (`triW` 1.49, `sprW`
1.53, `decW` 1.27, `gadW` 1.85).  The natural split into MaxHarmonic and "`S/max ≤ 2` on average"
fails (`not_maxShare`). -/
def MaxBudget : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (t : ℚ) ^ 2 * G.maxCost ≤ 2 * G.triangles * G.maxHarm

/-- Weighted averaging (believed): some triangle has `S(T) ≤ maxCost/maxHarm ≤ 2τ/t²`. -/
theorem minTriangle_of_maxBudget (h : MaxBudget) : MinTriangleConjecture := by
  sorry

/-- The share half of the split (refuted by `not_maxShare`): `Σ_T S/max ≤ 2τ`.  With `MaxHarmonic` it
would make `y = 1/(2 max)` a budget packing.  `S/max = 2` exactly on both tight families. -/
def MaxShare : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    G.maxCost ≤ 2 * G.triangles

/-- Witness, `t = 3`, sizes `(3, 4, 6)` (from `runs/link_t234.jsonl`).  `V₀ → V₁` and `V₁ → V₂` are
complete, and each `z ∈ V₂` points to two of the three vertices of `V₀`.  Every triangle has
codegrees `(4, 2, 4)`, so `S = 10` and `S/max = 5/2`.  `τ = 48`, and `Σ S/max = 120 > 96`. -/
def shareW : Tri 3 4 6 where
  e01 _ _ := true
  e12 _ _ := true
  e20 := ![![true, false, true], ![false, true, true], ![true, false, true], ![true, true, false],
    ![true, true, false], ![false, true, true]]

theorem shareW_facts : shareW.IsCluster 3 ∧ Unbalanced 3 3 4 6 ∧ shareW.triangles = 48 ∧
    shareW.maxCost = 120 := by
  refine ⟨⟨?_, ?_, ?_⟩, by unfold Unbalanced; decide, ?_, ?_⟩ <;> native_decide

theorem not_maxShare : ¬ MaxShare := by
  intro h
  have := h 3 3 4 6 shareW (by norm_num) shareW_facts.2.1 shareW_facts.1
  rw [shareW_facts.2.2.1, shareW_facts.2.2.2] at this
  norm_num at this

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Arc-local lower bounds for `Σ_{T∋a} 1/max`, summed over one pair:
`Σ_{a = p → q} min(1, τ(a)/in(q), τ(a)/out(p))`.  Each term is valid because every triangle through
`a` has its other two codegrees at most `in(q)` and `out(p)`. -/
def pairArc0 : ℚ := ∑ p : Fin a × Fin b, if 0 < G.cod01 p.1 p.2 then
  min 1 (min ((G.cod01 p.1 p.2 : ℚ) / G.in1 p.2) ((G.cod01 p.1 p.2 : ℚ) / G.out0 p.1)) else 0
def pairArc1 : ℚ := ∑ p : Fin b × Fin c, if 0 < G.cod12 p.1 p.2 then
  min 1 (min ((G.cod12 p.1 p.2 : ℚ) / G.in2 p.2) ((G.cod12 p.1 p.2 : ℚ) / G.out1 p.1)) else 0
def pairArc2 : ℚ := ∑ p : Fin c × Fin a, if 0 < G.cod20 p.1 p.2 then
  min 1 (min ((G.cod20 p.1 p.2 : ℚ) / G.in0 p.2) ((G.cod20 p.1 p.2 : ℚ) / G.out2 p.1)) else 0

end Tri

/-- **Arc-local reduction of MaxHarmonic** (refuted by `not_pairArcBound`).  Some pair has
`pairArc ≥ t²`.  It would give `MaxHarmonic`: each triangle has exactly one arc in the pair, and
`Σ_{T∋a} 1/max ≥ min(1, τ(a)/in(q), τ(a)/out(p))`.

It is tight by hand on both families: `K(t,t,2t)` in all three pairs, and anti in pairs `01` and `20`
(pair `12` gives 3/4).  All 1040 run clusters, the witnesses (`decW` 1.125 is lowest) and 20 anneals
pass at exactly 1.  But graphons crush it (`not_pairArcBound`). -/
def PairArcBound : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (t : ℚ) ^ 2 ≤ G.pairArc0 ∨ (t : ℚ) ^ 2 ≤ G.pairArc1 ∨ (t : ℚ) ^ 2 ≤ G.pairArc2

/-- **The arc-local reduction fails** (believed; graphon only).  `continuous_spec.py K MODE --pairarc`
reaches `0.149` (`k = 4`) and `0.160` (`k = 3`, anti, seed 2: `runs/cont_pairarc.jsonl`), while
`MaxHarmonic` stays at exactly 1 on the same search space.  The `k = 3` minimiser routes its triangles
through a density-`0.083` piece.  Its codegrees are small next to the endpoint degrees, which are
dominated by arcs in no triangle.  A finite witness needs a quasi-random blow-up with fractional
densities. -/
theorem not_pairArcBound : ¬ PairArcBound := by
  sorry

/-! ### Integer covers: the vertex-deletion induction -/

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- An arc set `F = (f₀, f₁, f₂)` of `G` that meets every triangle. -/
def IsCover (f₀ : Fin a → Fin b → Bool) (f₁ : Fin b → Fin c → Bool) (f₂ : Fin c → Fin a → Bool) : Prop :=
  (∀ i j, f₀ i j = true → G.e01 i j = true) ∧ (∀ j k, f₁ j k = true → G.e12 j k = true) ∧
  (∀ k i, f₂ k i = true → G.e20 k i = true) ∧
  ∀ p, G.isTri p = true → (f₀ p.1 p.2.1 || f₁ p.2.1 p.2.2 || f₂ p.2.2 p.1) = true

end Tri

/-- The number of arcs in `F = (f₀, f₁, f₂)`. -/
def arcCount {a b c : ℕ} (f₀ : Fin a → Fin b → Bool) (f₁ : Fin b → Fin c → Bool)
    (f₂ : Fin c → Fin a → Bool) : ℕ :=
  (Finset.univ.filter fun q : Fin a × Fin b => f₀ q.1 q.2).card +
    (Finset.univ.filter fun q : Fin b × Fin c => f₁ q.1 q.2).card +
    (Finset.univ.filter fun q : Fin c × Fin a => f₂ q.1 q.2).card

/-- The number of arcs of `F` with an endpoint in the transversal `{i, j, k}`. -/
def tripleInc {a b c : ℕ} (f₀ : Fin a → Fin b → Bool) (f₁ : Fin b → Fin c → Bool)
    (f₂ : Fin c → Fin a → Bool) (i : Fin a) (j : Fin b) (k : Fin c) : ℕ :=
  (Finset.univ.filter fun q : Fin a × Fin b => f₀ q.1 q.2 && (decide (q.1 = i) || decide (q.2 = j))).card +
    (Finset.univ.filter fun q : Fin b × Fin c => f₁ q.1 q.2 && (decide (q.1 = j) || decide (q.2 = k))).card +
    (Finset.univ.filter fun q : Fin c × Fin a => f₂ q.1 q.2 && (decide (q.1 = k) || decide (q.2 = i))).card

/-- **PartCover** (proved by hand, not yet in Lean).  Let every vertex of `Vⱼ` have slack
`σ(v) = deg(v) − |V_{j+1}| ≥ tⱼ`.  Then every triangle cover has at least `min(t₀t₁, t₁t₂, t₂t₀)` arcs.
It is exact on every complete `K(a, b, c)` (slacks `(c, a, b)`, cover `min(ab, bc, ca)`).
No unbalance is needed.

Proof, by induction on the number of vertices.  Write `Φ(t) = min(t₀t₁, t₁t₂, t₂t₀)`.
* **Empty parts.**  If `Vⱼ` is empty and `V_{j+1}` is not, a `V_{j+1}` vertex has `deg = out ≤ |V_{j+2}|`.
  So `t_{j+1} = 0` and `Φ = 0`.  Hence the claim is trivial whenever some part is empty.
* **Setup.**  Let `F` be a cover and `G′ = G − F`, which is triangle-free.  Write `x(v)` for the
  `G′`-in-degree and `ℓ(v)` for the number of `F`-arcs at `v`.
* **Key inequality.**  Take a `G′`-arc `u → v` with `v ∈ Vⱼ` and `W = V_{j+1}`.  Triangle-freeness
  gives `x(u) + out′(v) ≤ |W|`, and `out′(v) ≥ |W| + tⱼ − ℓ(v) − x(v)`.  So
  `ℓ(v) ≥ tⱼ + x(u) − x(v)`.
* **Degenerate case: some `v ∈ Vⱼ` has `x(v) = 0`.**
  * Every `G`-in-arc of `v` is in `F`, and there are `in(v) ≥ σ(v) ≥ tⱼ` of them.
  * Delete `v`.  The parameters stay valid with `t_{j+1}` lowered by 1:
    `V_{j−1}` loses at most one neighbour but also one from its demand, `Vⱼ` is unaffected, and
    `V_{j+1}` loses at most 1.
  * `Φ` drops by at most `tⱼ`.  The term `tⱼt_{j+1}` drops by `tⱼ`.  The term `t_{j+1}t_{j−1}`
    drops by `t_{j−1}`.  When `t_{j−1} > tⱼ` it stays at least `tⱼ(t_{j+1} − 1)`.
  * So `|F| ≥ tⱼ + Φ(t′) ≥ Φ(t)`.
* **Generic case: every `x(v) ≥ 1`.**
  * Let `vⱼ` minimise `x` on `Vⱼ`, with value `mⱼ`.  It has a `G′`-in-neighbour `u ∈ V_{j−1}`
    with `x(u) ≥ m_{j−1}`.  So `ℓ(vⱼ) ≥ tⱼ + m_{j−1} − mⱼ`, and summing cyclically gives
    `Σ ℓ(vⱼ) ≥ t₀ + t₁ + t₂`.
  * At most 3 `F`-arcs join two of these vertices, so the transversal meets at least
    `t₀ + t₁ + t₂ − 3` arcs of `F`.
  * Delete the transversal.  Every demand drops by 1, every degree by at most 2, and the
    parameters become `t − 1`.
  * If every `tⱼ ≥ 2`, then `Φ(t) − Φ(t − 1) ≤ tᵢ + tₖ − 1 ≤ t₀ + t₁ + t₂ − 3`, where `(i, k)` is
    the pair minimising `Φ(t − 1)`.
  * If some `t_l = 1`, then `Φ(t) ≤ min(tᵢ, tₖ) ≤ tᵢ + tₖ − 2`, unless `tᵢ = tₖ = 1`.  In that
    case `Φ = 1`, and `G` has a triangle: take `v` of least `G`-in-degree and any in-neighbour `u`,
    so `τ(u → v) ≥ t + in(u) − in(v) ≥ 1`.

Evidence: 1600 corpus clusters and 5942 random graphs with `σ ≥ 0`
(`scripts/bes-triangles/triple_lemma.py sigma … --part`, `runs/partcover_corpus.txt`) give minimum gap exactly 0.
The sibling with `Σ_{v∈Vⱼ} σ(v)` in place of the products fails by 1 on random graphs. -/
def PartCover : Prop :=
  ∀ (a b c : ℕ) (G : Tri a b c) (t₀ t₁ t₂ : ℕ), 0 < a + b + c →
    (∀ i, b + t₀ ≤ G.deg0 i) → (∀ j, c + t₁ ≤ G.deg1 j) → (∀ k, a + t₂ ≤ G.deg2 k) →
    ∀ f₀ f₁ f₂, G.IsCover f₀ f₁ f₂ → min (t₀ * t₁) (min (t₁ * t₂) (t₂ * t₀)) ≤ arcCount f₀ f₁ f₂

/-- The vertex-deletion induction above (proved by hand, not yet in Lean). -/
theorem partCover : PartCover := by
  sorry

/-- **IntCoverT2.**  Deleting fewer than `t²` arcs from an unbalanced `t`-cluster leaves a triangle.
It is the integer form of `FracCoverT2`, which implies it (a cover's indicator is a fractional cover).
It is tight on `K(t,t,2t)` and on `anti234`.  Proved by hand via `partCover`.  On its own it gives only
`τ ≥ t³/3`: a greedy arc-disjoint packing has at least `t²/3` triangles, each with `S ≥ 3t`. -/
def IntCoverT2 : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∀ f₀ f₁ f₂, G.IsCover f₀ f₁ f₂ → t ^ 2 ≤ arcCount f₀ f₁ f₂

/-- PartCover with `t₀ = t₁ = t₂ = t`.  Unbalance is used only to rule out the empty graph. -/
theorem intCoverT2_of_partCover (h : PartCover) : IntCoverT2 := by
  intro t a b c G ht hu hG f₀ f₁ f₂ hF
  have hpos : 0 < a + b + c := by
    by_contra h0
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : c = 0 := by omega
    simp [Unbalanced] at hu
    omega
  have := h a b c G t t t hpos hG.1 hG.2.1 hG.2.2 f₀ f₁ f₂ hF
  simpa [pow_two] using this

/-- **PartCount** (proved by hand, not yet in Lean).  This is the counting analogue of `PartCover`:
under the same per-part slack hypotheses, `τ ≥ t₀t₁t₂`.  It is exact on every complete `K(a, b, c)`
(`τ = abc`, slacks `(c, a, b)`).  For a `t`-cluster it gives `τ ≥ t³`, for any part sizes; Fang–Xu's
`clusterLower` has `6t³/5` but needs unbalance.

Proof, by induction on the number of vertices.  As in `partCover`, an empty part forces `Ψ = t₀t₁t₂ = 0`.
* **Arc bound.**  For an arc `u → v` with `v ∈ Vⱼ`: `out(v) ≥ |V_{j+1}| + tⱼ − in(v)`, so
  `τ(u → v) ≥ in(u) + out(v) − |V_{j+1}| ≥ tⱼ + in(u) − in(v)`.
* **The vertex to delete.**  Let `vⱼ` minimise the in-degree on `Vⱼ`.  Write its value
  `mⱼ = tⱼ + eⱼ`, with `eⱼ ≥ 0` since `in ≥ σ ≥ tⱼ`.
  * The `eⱼ` cannot strictly increase all the way around the cycle, so some `j` has `eⱼ ≤ e_{j−1}`.
  * Summing the arc bound over the `mⱼ` in-arcs of `vⱼ` gives
    `τ(vⱼ) ≥ mⱼ(tⱼ + m_{j−1} − mⱼ) = mⱼ(t_{j−1} + e_{j−1} − eⱼ) ≥ tⱼ t_{j−1}`.
* **Delete `vⱼ`.**  As in `partCover`, the parameters stay valid with `t_{j+1}` lowered by 1.  So
  `τ ≥ τ(vⱼ) + t_{j−1}tⱼ(t_{j+1} − 1) ≥ t₀t₁t₂`.

Evidence: 1600 corpus clusters and 2988 random graphs with `σ ≥ 0`
(`scripts/bes-triangles/triple_lemma.py sigma … --count`) give minimum gap exactly 0. -/
def PartCount : Prop :=
  ∀ (a b c : ℕ) (G : Tri a b c) (t₀ t₁ t₂ : ℕ), 0 < a + b + c →
    (∀ i, b + t₀ ≤ G.deg0 i) → (∀ j, c + t₁ ≤ G.deg1 j) → (∀ k, a + t₂ ≤ G.deg2 k) →
    t₀ * t₁ * t₂ ≤ G.triangles

/-- The surplus-ordered vertex-deletion induction above (proved by hand, not yet in Lean). -/
theorem partCount : PartCount := by
  sorry

/-- **TripleLemma** (refuted by `not_tripleLemma`).  Every cover meets at least `2t − 1` arcs at some
transversal triple.  Deleting a transversal turns a `t`-cluster into a `(t−1)`-cluster, so this
would give IntCoverT2 by induction with the uniform parameter alone.  It is exact on `K(t,t,2t)` and
`anti234`, and it holds whenever no vertex has `G′`-in-degree 0 (the generic case of `partCover`).
It fails in the degenerate case, so the induction needs PartCover's per-part parameters. -/
def TripleLemma : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    ∀ f₀ f₁ f₂, G.IsCover f₀ f₁ f₂ → ∃ i j k, 2 * t - 1 ≤ tripleInc f₀ f₁ f₂ i j k

/-- `V₀`-neighbours of each `V₂`-vertex in `anti468`. -/
def anti468Nbr : ℕ → List ℕ
  | 0 => [0, 2] | 1 => [0, 3] | 2 => [2, 3] | 3 => [0, 1] | 4 => [1, 2] | 5 => [0, 1] | 6 => [1, 3]
  | _ => [2, 3]

attribute [local instance high] instBEqOfDecidableEq instLawfulBEq in
/-- The anti family at `t = 4`, `y = 6`: `V₀–V₁` and `V₁–V₂` complete, each `V₂`-vertex sees two
`V₀`-vertices, and each `V₀`-vertex sees four `V₂`-vertices. -/
def anti468 : Tri 4 6 8 where
  e01 _ _ := true
  e12 _ _ := true
  e20 k i := decide (i.val ∈ anti468Nbr k.val)

/-- Cover `F` = all 16 arcs `V₂ → V₀`.  A `V₀`-vertex carries 4, a `V₂`-vertex 2 and a `V₁`-vertex none,
so every transversal meets at most 6 < 7 arcs of `F`. -/
theorem anti468_facts : anti468.IsCluster 4 ∧ Unbalanced 4 4 6 8 ∧
    ∀ (i : Fin 4) (j : Fin 6) (k : Fin 8),
      tripleInc (fun _ _ => false) (fun _ _ => false) anti468.e20 i j k ≤ 6 := by
  refine ⟨?_, by unfold Unbalanced; decide, ?_⟩
  · unfold Tri.IsCluster; native_decide
  · native_decide

theorem not_tripleLemma : ¬ TripleLemma := by
  intro h
  obtain ⟨hc, hu, hinc⟩ := anti468_facts
  have hF : anti468.IsCover (fun _ _ => false) (fun _ _ => false) anti468.e20 := by
    refine ⟨by simp, by simp, fun _ _ h => h, fun p hp => ?_⟩
    simp only [Tri.isTri, Bool.and_eq_true] at hp
    simp [hp.2]
  obtain ⟨i, j, k, hk⟩ := h 4 4 6 8 anti468 (by norm_num) hu hc _ _ _ hF
  have := hinc i j k
  omega

/-- **VertexCount** (believed).  Under `PartCount`'s hypotheses, some part `Vⱼ` has every vertex in
at least `t_{j−1}tⱼ` triangles.  `partCount`'s proof gives this only for the in-degree argmin of a
part with `eⱼ ≤ e_{j−1}`.  Evidence: all 1600 corpus clusters (`triple_lemma.py vertex`). -/
def VertexCount : Prop :=
  ∀ (a b c : ℕ) (G : Tri a b c) (t₀ t₁ t₂ : ℕ), 0 < a + b + c →
    (∀ i, b + t₀ ≤ G.deg0 i) → (∀ j, c + t₁ ≤ G.deg1 j) → (∀ k, a + t₂ ≤ G.deg2 k) →
    (∀ i, t₂ * t₀ ≤ G.vtri0 i) ∨ (∀ j, t₀ * t₁ ≤ G.vtri1 j) ∨ (∀ k, t₁ * t₂ ≤ G.vtri2 k)

/-- The vertex-count route to 3/2 (refuted by `not_bigPartVertexBound`).  Some part of size at least
`3t/2` has every vertex in at least `t²` triangles.  With VertexCount this would give `τ ≥ (3/2)t³`.  It
holds on `K(t,t,2t)` (`V₂`) and on the anti family at `y = 3t/2` (`V₁`), but fails at `y = 5, t = 4`. -/
def BigPartVertexBound : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    (3 * t ≤ 2 * a ∧ ∀ i, t ^ 2 ≤ G.vtri0 i) ∨ (3 * t ≤ 2 * b ∧ ∀ j, t ^ 2 ≤ G.vtri1 j) ∨
      (3 * t ≤ 2 * c ∧ ∀ k, t ^ 2 ≤ G.vtri2 k)

/-- `V₀`-neighbours of each `V₂`-vertex in `anti458`. -/
def anti458Nbr : ℕ → List ℕ
  | 0 => [0, 2, 3] | 1 => [0, 1, 3] | 2 => [1, 2, 3] | 3 => [1, 2, 3] | 4 => [1, 2, 3] | 5 => [0, 1, 2]
  | 6 => [1, 2, 3] | _ => [0, 1, 3]

attribute [local instance high] instBEqOfDecidableEq instLawfulBEq in
/-- The anti family at `t = 4`, `y = 5`.  `V₀–V₁` and `V₁–V₂` are complete, each `V₂`-vertex sees three
`V₀`-vertices, and `τ = 120 = 1.875 t³`. -/
def anti458 : Tri 4 5 8 where
  e01 _ _ := true
  e12 _ _ := true
  e20 k i := decide (i.val ∈ anti458Nbr k.val)

/-- `V₀` and `V₁` are smaller than `3t/2 = 6`, and every `V₂`-vertex lies in `3 · 5 = 15 < 16` triangles. -/
theorem anti458_facts : anti458.IsCluster 4 ∧ Unbalanced 4 4 5 8 ∧ anti458.triangles = 120 ∧
    ∀ k, anti458.vtri2 k = 15 := by
  refine ⟨?_, by unfold Unbalanced; decide, by native_decide, by native_decide⟩
  unfold Tri.IsCluster; native_decide

theorem not_bigPartVertexBound : ¬ BigPartVertexBound := by
  intro h
  obtain ⟨hc, hu, -, hv⟩ := anti458_facts
  rcases h 4 4 5 8 anti458 (by norm_num) hu hc with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
  · omega
  · omega
  · have := h2 0
    rw [hv 0] at this
    norm_num at this

/-! ### The deletion game: 3/2 when some part is small -/

/-- **SmallPartBound** (believed).  An unbalanced `t`-cluster with some part smaller than `2t` has
`τ ≥ (3/2)t³`.

Mechanism: the **deletion game** (`scripts/bes-triangles/deletion_game.py --max`), which generalises `partCount`.
* **State.**  Part sizes `n` and per-part slack lower bounds `t`.  The lower bounds may go negative;
  clipping them at 0 is unsound.
* **Each round.**  The adversary names each part's min and max in-degree `mⱼ ≤ Mⱼ` in
  `[max(0, tⱼ), n_{j−1}]`.  We then delete either:
  * the in-degree argmin of `Vⱼ`, with gain `mⱼ·(tⱼ + m_{j−1} − mⱼ)₊`
    (the arc bound summed over its in-arcs, as in `partCount`), or
  * the in-degree argmax, with gain `(n_{j+1} + tⱼ − Mⱼ)₊·(t_{j+1} + Mⱼ − M_{j+1})₊`
    (the arc bound summed over its out-arcs).
* **Transition.**  The state becomes `nⱼ − 1, t_{j+1} − 1`, as in `partCover`.
* **Soundness.**  Every real graph is one play of the game, so the game value is a lower bound on `τ`.
* **Exactness.**  The value is exact on `K(t,t,t)`, `K(t,t,2t)`, every anti size `(t, y, 2t)` at
  `t = 2, 3, 4`, and the CP-SAT optima at `(4,4,6)`, `(4,5,6)`, `(4,4,8)`.

Evidence: with some part `< 2t`, the value is `≥ (3/2)t³` on every unbalanced size triple up to 10 at
`t = 2` (minimum exactly anti234) and up to 10 at `t = 3` (minimum `43/27` at `(5,8,10)`;
`runs/game_t*.txt`).  At `t = 3` even the all-big sizes up to 10 certify (minimum `45/27`).
The game is not enough in general.  At `t = 4`, sizes `(7, 11, 14)`, its value is `94 < 96 = (3/2)t³`.
The pure strategy there gives only 77 (`not_pureThreeHalves`).  The truth lies in `[89, 112]`
(CP-SAT, 600 s: best 112, bound 89).  So per-round in-degree extremes cannot carry 3/2 at mid sizes.
Restricting that adversary to edge-count-consistent states (`--edge`) leaves the value at 94.

**The memory game fixes it** (`deletion_game.VMem`).  The memoryless adversary re-picks
`(m, M)` every round, but a real deletion is rigid.  Deleting `v ∈ Vⱼ` leaves `V_{j−1}`'s in-degrees
exactly unchanged (they count `V_{j+1}`).  `Vⱼ` loses only its argmin (`Mⱼ` stays) or argmax (`mⱼ` stays).
`V_{j+1}`'s in-degrees each drop by at most 1, so `m_{j+1}` and `M_{j+1}` each fall by 0 or 1.
Carrying `(m, M)` in the state and allowing only these transitions keeps the game sound.
* At `(7, 11, 14)`, `t = 4`, its value is `112`, equal to CP-SAT's graph, so the true minimum there is
  exactly `112 = (7/4)t³`.
* On that graph, replaying the moves with its true state (`game_on_graph.py`) collects every `τ(v)`
  exactly: the gain formulas are tight, and only the memoryless adversary was loose.
* It certifies `τ ≥ ⌈(3/2)t³⌉` at every unbalanced size up to 9 at `t = 3`, at every size up to 10 with
  smallest part `< 3t` at `t = 2`, and at `(7, 11, 14)`, `t = 4` (`deletion_game.py memscan`).
A general-`t` proof needs a closed-form potential for the memory game. -/
def SmallPartBound : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    min a (min b c) < 2 * t → 3 * t ^ 3 ≤ 2 * G.triangles

/-- **BigPartBound** (believed).  An unbalanced `t`-cluster whose parts all have size at least `2t`
has `τ ≥ 2t³`.  CP-SAT optima at `t = 2` are exactly 16 at `(4,4,6)`, `(4,5,6)`, `(4,4,8)`, `(4,6,8)` and
`(4,6,9)` (`scripts/bes-triangles/cluster.py --any`).  The deletion game is too weak here at `t = 2`: it gives `t³` at every
such size up to 10, because per-part in-degree extremes forget the edge counts.  At `t = 3`, sizes ≤ 10, it
gives at least `(5/3)t³`, so the gap may be a small-`t` effect.  The memory game (see `SmallPartBound`)
reaches the CP-SAT value 16 at all five sizes above.  It still fails once every part is at least `3t`:
at `(6, 6, 8)`, `t = 2`, it gives 10, while CP-SAT finds 16.  All 87 of its failures at `t = 2`, sizes ≤ 10,
are of this kind. -/
def BigPartBound : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → Unbalanced t a b c → G.IsCluster t →
    2 * t ≤ min a (min b c) → 2 * t ^ 3 ≤ G.triangles

/-- The two regimes give the 3/2 cluster bound. -/
theorem threeHalves_of_parts (hs : SmallPartBound) (hb : BigPartBound) (t a b c : ℕ) (G : Tri a b c)
    (ht : 0 < t) (hu : Unbalanced t a b c) (hG : G.IsCluster t) : 3 * t ^ 3 ≤ 2 * G.triangles := by
  by_cases h : min a (min b c) < 2 * t
  · exact hs t a b c G ht hu hG h
  · have := hb t a b c G ht hu hG (by omega)
    have : t ^ 3 ≤ 2 * t ^ 3 := by omega
    omega

/-- The guaranteed gain of one pure-strategy deletion from a part of size `r` with previous part of
size `p` and next part of size `q`, at slack `t`:
`min_{t ≤ M ≤ p} max(M(2t − M)₊, (q + t − M)₊ (t + M − r)₊)`.  `ℕ` subtraction is the `(·)₊`. -/
def pureGain (t p q r : ℕ) : ℕ :=
  if h : t ≤ p then
    (Finset.Icc t p).inf' ⟨t, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun M =>
      max (M * (2 * t - M)) ((q + t - M) * (t + M - r))
  else 0

/-- **PureBound** (proved by hand, not yet in Lean).  For every `t`-cluster and every part `j`,
`τ ≥ nⱼ · pureGain t n_{j−1} n_{j+1} nⱼ`.

Proof: delete `Vⱼ` one vertex at a time.  At step `k`, `V_{j−1}` and `Vⱼ` keep slack `≥ t`, while
`V_{j+1}` keeps slack `≥ t − k`.  Let `m ≤ M` be the least and greatest in-degree on `Vⱼ`, both in `[t, p]`.
* **A-move: delete the argmin `v`.**  Every in-neighbour has in-degree `≥ t`, so the arc bound gives
  `τ(v) ≥ m(2t − m)₊`.  This is decreasing in `m ≥ t`, so it is at least `M(2t − M)₊`.
* **B-move: delete the argmax `w`.**  It has `out(w) ≥ q + t − M`.  Each out-neighbour `u` has
  `in(u) ≤ r − k`, so `τ(w → u) ≥ (t − k) + M − (r − k) = t + M − r`; the step index cancels.
* Each step therefore gains at least `pureGain`, and there are `r = nⱼ` steps.  As in `partCount`, `τ`
  splits as `τ(v) + τ(G − v)`.

Exact on `K(t,t,t)`, `K(t,t,2t)` and every anti size, where it equals the full deletion game.  It also
equals the game on every size triple with a part below `2t` at `t = 2` (sizes ≤ 10) and `t = 3`
(sizes ≤ 8; `deletion_game.py pure --cmp`, `pure_bound.py check`). -/
def PureBound : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), G.IsCluster t →
    a * pureGain t c b a ≤ G.triangles ∧ b * pureGain t a c b ≤ G.triangles ∧
      c * pureGain t b a c ≤ G.triangles

/-- The pure deletion strategy (proved by hand, not yet in Lean). -/
theorem pureBound : PureBound := by
  sorry

/-- **PureThreeHalves** (refuted by `not_pureThreeHalves`).  For `t`-unbalanced sizes with some part
below `2t`, some part `j` has `nⱼ · pureGain ≥ (3/2)t³`.  With `pureBound` it would prove
`SmallPartBound`.  It holds at every size up to `≈ 2.7t` for `t ≤ 6`, with minimum exactly the anti family,
but the continuous form dips to `≈ 1.203` near sizes `(1.75, 2.75, 3.5)·t` (`pure_bound.py grid … --small`). -/
def PureThreeHalves : Prop :=
  ∀ t a b c : ℕ, 0 < t → Unbalanced t a b c → t ≤ min a (min b c) → min a (min b c) < 2 * t →
    3 * t ^ 3 ≤ 2 * max (a * pureGain t c b a) (max (b * pureGain t a c b) (c * pureGain t b a c))

/-- At `t = 4`, sizes `(7, 11, 14)`: the three pure values are at most `77 < 96 = (3/2)·4³`. -/
theorem pure_7_11_14 :
    max (7 * pureGain 4 14 11 7) (max (11 * pureGain 4 7 14 11) (14 * pureGain 4 11 7 14)) = 77 := by
  native_decide

theorem not_pureThreeHalves : ¬ PureThreeHalves := by
  intro h
  have := h 4 7 11 14 (by norm_num) (by unfold Unbalanced; decide) (by decide) (by decide)
  rw [pure_7_11_14] at this
  norm_num at this

end LeanFormalizations.BesTriangles
