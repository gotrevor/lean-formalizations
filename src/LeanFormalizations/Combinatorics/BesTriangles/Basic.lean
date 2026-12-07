/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Bollobás–Erdős–Szemerédi tripartite triangles: definitions

`f(n,t)` is the least number of triangles in a tripartite graph with `n` vertices per part and
minimum degree at least `n + t` (BES 1975; UCSD Erdős graph problems, Random graphs #9).

A tripartite graph is stored with its edges grouped cyclically `V₀ → V₁ → V₂ → V₀`.  The
orientation is bookkeeping only; it matches Fang–Xu (arXiv:2609.20590, §3), whose cluster
condition reads `d(u) ≥ |V_{i+1}| + t` for `u ∈ Vᵢ`.
-/

namespace LeanFormalizations.BesTriangles

/-- A tripartite graph with parts `Fin a`, `Fin b`, `Fin c`. -/
structure Tri (a b c : ℕ) where
  e01 : Fin a → Fin b → Bool
  e12 : Fin b → Fin c → Bool
  e20 : Fin c → Fin a → Bool

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- Number of triangles. -/
def triangles : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b × Fin c =>
    G.e01 p.1 p.2.1 && G.e12 p.2.1 p.2.2 && G.e20 p.2.2 p.1).card

/-- Degree of a vertex of `V₀`. -/
def deg0 (i : Fin a) : ℕ :=
  (Finset.univ.filter fun j => G.e01 i j).card + (Finset.univ.filter fun k => G.e20 k i).card

/-- Degree of a vertex of `V₁`. -/
def deg1 (j : Fin b) : ℕ :=
  (Finset.univ.filter fun i => G.e01 i j).card + (Finset.univ.filter fun k => G.e12 j k).card

/-- Degree of a vertex of `V₂`. -/
def deg2 (k : Fin c) : ℕ :=
  (Finset.univ.filter fun j => G.e12 j k).card + (Finset.univ.filter fun i => G.e20 k i).card

/-- Every vertex has degree at least `m`. -/
def MinDegGe (m : ℕ) : Prop :=
  (∀ i, m ≤ G.deg0 i) ∧ (∀ j, m ≤ G.deg1 j) ∧ (∀ k, m ≤ G.deg2 k)

/-- The cyclic cluster condition: `u ∈ Vᵢ` has degree at least `|V_{i+1}| + t`. -/
def IsCluster (t : ℕ) : Prop :=
  (∀ i, b + t ≤ G.deg0 i) ∧ (∀ j, c + t ≤ G.deg1 j) ∧ (∀ k, a + t ≤ G.deg2 k)

end Tri

/-- Fang–Xu's `t`-unbalance: the largest part exceeds the smallest by at least `t`. -/
def Unbalanced (t a b c : ℕ) : Prop := t ≤ max a (max b c) - min a (min b c)

/-- The unbalance orientation the gluing construction needs: up to rotation, `|V_{i+1}| ≥ |Vᵢ| + t`. -/
def DirUnbalanced (t a b c : ℕ) : Prop := a + t ≤ b ∨ b + t ≤ c ∨ c + t ≤ a

/-- Cost of the Fang–Xu cluster with parameter `p`: `p · max(t², (p+t)(2t−p))`. -/
def fxCluster (t p : ℕ) : ℕ := p * max (t ^ 2) ((p + t) * (2 * t - p))

/-- The best Fang–Xu cluster, minimised over `t ≤ p ≤ 2t`. -/
def fxMin (t : ℕ) : ℕ :=
  (Finset.Icc t (2 * t)).inf' ⟨t, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fxCluster t)

/-- Hand values: `t = 1, 2, 3, 4` give `2, 15, 45, 112` (at `p = 1, 3, 5, 7`). -/
theorem fxMin_small : fxMin 1 = 2 ∧ fxMin 2 = 15 ∧ fxMin 3 = 45 ∧ fxMin 4 = 112 := by
  decide

end LeanFormalizations.BesTriangles
