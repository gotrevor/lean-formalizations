/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.BesTriangles.TwoClass
import LeanFormalizations.Combinatorics.BesTriangles.ArcCodegree

/-!
# `Maze.lean`: closed routes, as Lean data

One row per route walked and closed, so a hall is recognised before it is re-entered.  Each row
cites the declarations its verdict rests on through `mazeLinks`, and the `#guard`s at the end fail
the build on a row whose reasons are prose only.

Adding a row: state the obstruction in Lean first, then add the `Hall` and its `Link`.  Rows are
never deleted; a reopened hall keeps its row and gains a note.
-/

namespace LeanFormalizations.BesTriangles

open Tri

namespace Tri

variable {a b c : ℕ} (G : Tri a b c)

/-- The first `t` vertices of each part have the largest out-degrees there (Fang–Xu's `Sᵢ`). -/
def TopOut (t : ℕ) : Prop :=
  (∀ i i' : Fin a, i.val < t → t ≤ i'.val → G.out0 i' ≤ G.out0 i) ∧
  (∀ j j' : Fin b, j.val < t → t ≤ j'.val → G.out1 j' ≤ G.out1 j) ∧
  (∀ k k' : Fin c, k.val < t → t ≤ k'.val → G.out2 k' ≤ G.out2 k)

/-- Triangles meeting `S = S₀ ∪ S₁ ∪ S₂`, where `Sᵢ` is the first `t` vertices of each part. -/
def meetS (t : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b × Fin c =>
    G.e01 p.1 p.2.1 && G.e12 p.2.1 p.2.2 && G.e20 p.2.2 p.1 &&
      (decide (p.1.val < t) || decide (p.2.1.val < t) || decide (p.2.2.val < t))).card

end Tri

instance (t : ℕ) {a b c : ℕ} (G : Tri a b c) : Decidable (G.TopOut t) := by
  unfold Tri.TopOut; infer_instance

/-- A local strengthening of Fang–Xu's Lemma 4.4 (which gives `meetS ≥ t³`): for an oriented
cluster, the triangles meeting the top-out-degree sets alone already reach `fxMin`.  In the
Fang–Xu cluster every triangle meets `S`. -/
def MeetSConjecture : Prop :=
  ∀ (t a b c : ℕ) (G : Tri a b c), 0 < t → a + t ≤ b → G.IsCluster t → G.TopOut t →
    fxMin t ≤ G.meetS t

/-- Two disjoint blocks on sizes `(4, 6, 4)`: `S` spans a `K_{2,2,2}`, and the remaining vertices
form a second dense block that `S` does not touch.  Found by CP-SAT (`scripts/bes-triangles/meetS.py 2 4 6 4`,
optimum 8, proved). -/
def w464 : Tri 4 6 4 where
  e01 i j := decide (i.val < 2) || decide (2 ≤ j.val)
  e12 j k := decide (j.val < 2) || decide (2 ≤ k.val)
  e20 k i := decide (k.val < 2) || decide (2 ≤ i.val)

theorem w464_facts :
    w464.IsCluster 2 ∧ w464.TopOut 2 ∧ w464.meetS 2 = 8 ∧ w464.triangles = 24 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide

/-- **Refuted**: `w464` is oriented (`4 + 2 ≤ 6`) with only `8 = t³` triangles meeting `S`, below
`fxMin 2 = 15`.  Fang–Xu's `t³` is tight even for oriented clusters, so no argument confined to the
first layer `S` reaches `fxMin`. -/
theorem not_meetSConjecture : ¬ MeetSConjecture := by
  intro h
  obtain ⟨hc, ht, hm, -⟩ := w464_facts
  have := h 2 4 6 4 w464 (by norm_num) (by norm_num) hc ht
  rw [hm, fxMin_small.2.1] at this
  omega

namespace Maze

/-- A row's Lean record: the declarations its verdict rests on, and (for a `wall` row) the
`def … : Prop` nodes whose truth would reopen it.  The names are ``` ``Foo.bar ``` literals, so the
elaborator rejects a missing declaration and a rename breaks the build. -/
structure Link where
  row : String
  decls : List Lean.Name
  reopen : List Lean.Name := []

/-- The shape of a closed route. -/
inductive Verdict where
  /-- A counterexample or computation kills the mechanism. -/
  | refuted
  /-- The method is sound but provably too weak for the target. -/
  | tooWeak
  /-- Sound, needs an input nobody has; parked with a reopen condition. -/
  | wall
  deriving DecidableEq, Repr

/-- One walked hall. -/
structure Hall where
  name : String
  verdict : Verdict
  /-- Why it closed, in a sentence or two.  The `Link` carries the Lean record. -/
  reason : String

def register : List Hall := [
  ⟨"unoriented cluster bound", .refuted,
    "anti234 has 12 < fxMin 2 = 15; the anti family costs (3/2)t³.  Any argument that ignores " ++
    "the cyclic orientation of the unbalance caps at f ≥ 3t³."⟩,
  ⟨"top-t meet count", .refuted,
    "Triangles meeting Fang–Xu's S can be exactly t³ on an oriented cell (w464), so a first-layer " ++
    "count cannot give fxMin; any proof must see the triangles away from S."⟩,
  ⟨"type-level LP of arc + degree inequalities", .tooWeak,
    "scripts/bes-triangles/lp_relax.py (degree pairs; 3.5 at (5,7,5), truth 15) and lp_edge.py (arc types " ++
    "with (·)₊ and per-type triangle consistency; exact on small cells, 8 at (8,10,8) where " ++
    "Fang–Xu prove ≥ 10).  Diagnosis: the fake puts up to 18 arcs between type classes with only " ++
    "6.75 vertex pairs (ν ≤ μ·μ is bilinear and was omitted).  The arc inequalities themselves are " ++
    "not the problem: on real graphs, max_i L_i (arcsum_exact.py) matches the cell optima.  Reopen " ++
    "as the graph-level Φ (Circulation.lean), not as a type LP."⟩,
  ⟨"triangle-free relaxation Ψ (arcs + potentials only)", .refuted,
    "Ψ = min_p max_i Σ_{class i}(t + p(u) − p(v))₊ ≤ Φ.  At t = 2 it stays ≥ 12 on every cell ≤ 6, " ++
    "but a 2-class anti graphon has Ψ/t³ → 3/√5 < 3/2 (psiW at t = 5).  The Φ of the same " ++
    "graphs stays ≈ 1.52, so the triangle hypergraph is doing real work; any 3/2 proof needs it."⟩,
  ⟨"fixed local in/out split for the Ψ₅ dual", .refuted,
    "Candidate closed forms for (λ, α, β), with λ and f left to the LP (split_bound.py, walk_bound.py). " ++
    "Half (α = β = λ/2) is the per-class Ψ dual and dies on psiW (171.4).  Harmonic " ++
    "(α = λ·o/deg) gives 184.4 < 187.5 on psiW.  Smaller-side-only zeroes the V₁ → V₂ arcs of " ++
    "anti234 (0).  Random-walk circulations with λ = max(α + β) give 4.69 on walkW, where Ψ₅ = 15.  " ++
    "The optimal splits are global, not functions of (io, o)."⟩,
  ⟨"two-class dual: drop the smallest part", .refuted,
    "The Ψ₅ dual with λ_U = 0 survives every test when U is chosen per cluster " ++
    "(TwoClassConjecture), but U is not the smallest part: dropW has max(88, 95) < 96 at t = 4 " ++
    "(graphon value 1.3817), nor the largest part (171.8 on psiW)."⟩,
  ⟨"one canonical circulation for the uniform dual", .refuted,
    "UniformVertexConjecture's dual is a circulation under unit vertex budgets.  Fixing its shape to " ++
    "one canonical circulation (matrix balancing, or a forward or backward stationary walk) and " ++
    "letting an LP pick the splits fails.  Balancing gives 107.2 < 121.5 on balW (t = 3), and every " ++
    "single shape fails on psiW.  The nonnegative combination of all three survives t = 2, 3, psiW " ++
    "(572.5 ≥ 562.5) and dropW (exact).  Open: whether that holds in general, and the split rule."⟩,
  ⟨"triangle circulation as the spectral certificate", .refuted,
    "c = τ(·) is a circulation, so (Σc)²/Σc² lower-bounds the spectral value, and with the " ++
    "telescoping Σ_{a∈T} τ(a) ≥ 3t it would give τ ≥ 3t³/2 directly.  It is exact at every t = 2, 3, 4 " ++
    "anneal, but averaging over all triangles fails: triW (t = 6) has heavy X₂ triangles with " ++
    "codegree-sum 68 and t²Στ(a)² > 2τ² while τ ≈ 4.4t³.  REOPEN IF a triangle weighting is " ++
    "found; the minimum triangle (MinTriangleConjecture) survives."⟩,
  ⟨"per-vertex harmonic bound on the part before the largest", .refuted,
    "HarmonicTriangle sums over any one part (each triangle has one vertex per part), so a local " ++
    "form would be n_i·h(u) ≥ t²/2 for every u ∈ V_i, h(u) = Σ_{T∋u} 1/S(T).  With V_{i+1} the " ++
    "largest part it holds with equality on every t = 2, 3, 4 anneal (900 clusters), but a sink " ++
    "class in the largest part leaves a vertex of V_i in no triangle at all (locW, h = 0).  " ++
    "Exempting them and scaling by the count m_i of the rest also fails: liveW (t = 3) has a vertex in " ++
    "6 triangles with S = 16, so m₀h = 27/8 < 9/2, and graphons drive it to ≈ 0.  The averaging over " ++
    "the part is essential; no per-vertex minimum works."⟩,
  ⟨"degree surrogates for the codegrees in HarmonicTriangle", .refuted,
    "Replacing τ(u→v) by its upper bound min(in(u), out(v)), in(u), or out(v) makes the harmonic sum " ++
    "a degree-weighted triangle count, but every version fails on the t = 2 scans: per-arc min 0.991 " ++
    "(degW, 111/56 < 2), in-sum 0.857, out-sum 0.625.  The true codegrees carry the bound."⟩,
  ⟨"every-vertex 2-local averaging on the part before the largest", .refuted,
    "LinkLocalConjecture with a canonical choice: every vertex of V_i (V_{i+1} largest) in a triangle.  " ++
    "It holds on all 936 finite clusters, but a private gadget x* → Y* → Z* → x* (gadW, t = 3) makes " ++
    "L(x*) = τ(x*) while S = |Y*| + |Z*| + 1, giving ratio 98/135; graphons drive it to ≈ 2.7/t.  The " ++
    "∃-vertex form survives.  The max-L vertex of that part fixes the gadget and passes all 949 finite " ++
    "clusters, but graphons push it to 0.48 (not_linkMaxLRuleV0, believed, no finite witness yet).  " ++
    "REOPEN IF a vertex rule survives the graphon search."⟩,
  ⟨"edge-count lift of the k = 1 proof to HarmonicTriangle", .refuted,
    "At k = 1 the harmonic sum is 1/Σ 1/eᵢ and DecoupledClassBound bounds Σ 1/eᵢ from degrees.  The lift " ++
    "Σ_T 1/S(T) ≥ 1/Σ 1/eᵢ fails with all arcs (triangle-free padding of K(t,t,2t)) and with live arcs " ++
    "(liveEW, t = 2, (6,4,5): 0.754), likely because 1/Σ 1/Wᵢ is superadditive over differently oriented blocks; " ++
    "the averaged form ∃T, S(T) ≤ Σ τ/eᵢ (all arcs) fails by dilution (not_avgTriangle, 0.52 on scans).  " ++
    "The size-only constant S(T) ≤ τ Σ 1/Lᵢ (Lᵢ the decoupled degree bounds, immune to padding) fails too " ++
    "(not_sumDecoupledTriangle, decW: 19/28), so the k = 1 slack does not pass to triangles.  " ++
    "REOPEN IF a localisation below the part-pair level (per block or per vertex class) is found."⟩,
  ⟨"live-object averaging for MinTriangle on the smallest part", .refuted,
    "Reading the tight set: both extremal families make all triangles equivalent, so a certificate must " ++
    "average.  Uniform and every fixed-part average die on triW.  Uniform-over-live-arcs of a smallest part " ++
    "dies on sprW (t = 8, 0.814): a vertex z′ with V_{i+1} → z′ → V_i keeps the cluster and makes every arc " ++
    "of pair i live at large S.  The vertex form dies on a k = 2 graphon near-tie (not_vertexAvgSmallest, " ++
    "believed).  The pooled live-arc average dies on sprW too (0.881), and the best-part vertex average dies on k = 4 " ++
    "graphons (not_vertexAvgBest, 0.507, believed).  The best-part arc average survives (BestPartArcAvg).  " ++
    "REOPEN IF the weighting is robust to sprinkling."⟩,
  ⟨"split MaxBudget into a packing size bound and a cost share", .refuted,
    "The explicit packing y = 1/max_{a∈T} τ(a) has size ≥ t² (MaxHarmonic, survives) and S/max = 2 on both " ++
    "tight families, so halving it would be a budget packing if Σ S/max ≤ 2τ.  That share bound fails " ++
    "(not_maxShare, shareW: S/max = 5/2 on every triangle); the joint form MaxBudget survives.  " ++
    "REOPEN IF a cost bound that uses unbalance is found."⟩,
  ⟨"arc-local reduction of MaxHarmonic via endpoint degrees", .refuted,
    "Bounding the other two codegrees of every triangle through a = p → q by in(q) and out(p) gives the " ++
    "arc-local PairArcBound (some pair has Σ min(1, τ/in, τ/out) ≥ t²).  It is tight on both families and " ++
    "passes all finite data, but graphons reach 0.149 (not_pairArcBound, believed): the endpoint degrees count " ++
    "arcs in no triangle.  REOPEN IF the degrees are replaced by triangle-supported degrees."⟩,
  ⟨"class-merging symmetrisation of HarmonicTriangle graphons", .refuted,
    "Merging the classes of one part keeps the sizes and the linear degree constraints, so a harm-monotone " ++
    "merge would reduce every k to the proved k = 1 case.  Unconstrained, merging a source class with a sink " ++
    "class creates triangles (ratio 1e-4); under the cluster constraints every part's merge can raise harm " ++
    "(not_mergeMonotoneK2: 0.749, 0.758, 0.686 at 2·harm ≈ 8.1, exact rationals).  " ++
    "REOPEN IF a merge rule constrained to near-tight graphons is found (a \"never crosses 1/2\" form is just the target)."⟩,
  ⟨"uniform-parameter vertex-deletion induction for IntCoverT2", .refuted,
    "Deleting a transversal turns a t-cluster into a (t−1)-cluster, so a transversal meeting 2t − 1 cover " ++
    "arcs would close IntCoverT2 (TripleLemma).  It holds in the generic case but fails on anti468 with F = " ++
    "all V₂ → V₀ arcs (6 < 7, not_tripleLemma).  Superseded: per-part slack parameters close it (partCover)."⟩,
  ⟨"vertex-count route from partCount to 3/2", .refuted,
    "partCount's induction bounds the triangles at single vertices.  The 3/2 route would need a part of size " ++
    "≥ 3t/2 all of whose vertices lie in ≥ t² triangles.  anti458 (τ = 1.875t³) has none: V₀, V₁ are too small and " ++
    "every V₂ vertex has 15 < 16 (not_bigPartVertexBound).  Unbalance must enter through averaging, not per-vertex minima."⟩,
  ⟨"min/max in-degree deletion game when every part is at least 2t", .tooWeak,
    "The deletion game (SmallPartBound's mechanism) is exact on the extremal families and certifies 3/2 whenever " ++
    "some part is below 2t, but with all parts ≥ 2t its value is t³ against a true 2t³ (CP-SAT, (4,6,8) at t = 2).  " ++
    "Edge-count-consistent states don't help, and the memory game (rigid (m, M) transitions) reaches 16 at (4,6,8) " ++
    "but gives 10 < 12 at (6,6,8), t = 2 (CP-SAT 16): every memory-game failure at t = 2, sizes ≤ 10, has all parts ≥ 3t.  " ++
    "REOPEN IF the game state carries more than per-part degree extremes, or with a separate BigPartBound argument."⟩,
  ⟨"pure or min/max-in-degree deletion game for SmallPartBound", .refuted,
    "Deleting one part at a time with the in-arc and out-arc bounds gives τ ≥ max_j nⱼ·pureGain (pureBound), " ++
    "exact on the extremal families.  It certifies 3/2 at every size up to ≈ 2.7t for t ≤ 6, but at t = 4, " ++
    "(7, 11, 14) the pure value is 77 (not_pureThreeHalves) and the full mixed game only 94 < 96, while CP-SAT " ++
    "finds 112.  The reopen condition fired (2026-10-10): the memory game, which carries each part's (m, M) " ++
    "with only real transitions, gives exactly 112 there and certifies 3/2 at every small-part size scanned "++
    "(SmallPartBound).  The memoryless game stays refuted."⟩,
  ⟨"edge-count-consistent adversary for the memoryless deletion game", .refuted,
    "Summing in(v) + out(v) ≥ n_{j+1} + tⱼ over Vⱼ gives a sound restriction on the adversary's (m, M), " ++
    "but the value at (7, 11, 14), t = 4 stays 94 < 96 (deletion_game.py --edge).  The adversary's cheat is " ++
    "temporal (it re-picks frozen in-degree extremes between rounds), not an aggregate inconsistency."⟩ ]

def mazeLinks : List Link := [
  ⟨"unoriented cluster bound", [``not_clusterConjectureAny, ``anti_family], []⟩,
  ⟨"top-t meet count", [``not_meetSConjecture, ``w464_facts], []⟩,
  ⟨"type-level LP of arc + degree inequalities",
    [``Literature.FangXu.arcInequality, ``Literature.FangXu.clusterLower, ``phi_le_triangles], []⟩,
  ⟨"triangle-free relaxation Ψ (arcs + potentials only)", [``not_psiBoundAt_five, ``psiW_facts], []⟩,
  ⟨"fixed local in/out split for the Ψ₅ dual", [``walkW_facts, ``psiW_facts, ``anti_family], []⟩,
  ⟨"two-class dual: drop the smallest part", [``not_dropSmallestZ, ``dropW_facts, ``TwoClassConjecture], []⟩,
  ⟨"one canonical circulation for the uniform dual", [``balW_facts, ``psiW_facts, ``UniformVertexConjecture], []⟩,
  ⟨"triangle circulation as the spectral certificate",
    [``not_triCirculationBound, ``triW_facts, ``MinTriangleConjecture], []⟩,
  ⟨"per-vertex harmonic bound on the part before the largest",
    [``not_preLargestInTriangle, ``locW_facts, ``not_liveLocalV0, ``liveW_facts,
      ``HarmonicTriangleConjecture], []⟩,
  ⟨"degree surrogates for the codegrees in HarmonicTriangle",
    [``not_degHarmonic, ``degW_facts, ``HarmonicTriangleConjecture], []⟩,
  ⟨"every-vertex 2-local averaging on the part before the largest",
    [``not_linkPreV0, ``gadW_facts, ``not_linkMaxLRuleV0, ``LinkLocalConjecture], []⟩,
  ⟨"edge-count lift of the k = 1 proof to HarmonicTriangle",
    [``not_harmonicLiveEdge, ``liveEW_facts, ``not_avgTriangle, ``not_sumDecoupledTriangle, ``decW_facts,
      ``HarmonicTriangleConjecture], []⟩,
  ⟨"live-object averaging for MinTriangle on the smallest part",
    [``not_arcAvgSmallest, ``sprW_facts, ``not_vertexAvgSmallest, ``not_vertexAvgBest, ``triW_facts,
      ``BestPartArcAvg], []⟩,
  ⟨"split MaxBudget into a packing size bound and a cost share",
    [``not_maxShare, ``shareW_facts, ``MaxHarmonic, ``MaxBudget], []⟩,
  ⟨"arc-local reduction of MaxHarmonic via endpoint degrees",
    [``not_pairArcBound, ``PairArcBound, ``MaxHarmonic], []⟩,
  ⟨"class-merging symmetrisation of HarmonicTriangle graphons",
    [``not_mergeMonotoneK2, ``MergeMonotoneK2, ``classLevelHelper], []⟩,
  ⟨"uniform-parameter vertex-deletion induction for IntCoverT2",
    [``not_tripleLemma, ``anti468_facts, ``TripleLemma, ``partCover], []⟩,
  ⟨"vertex-count route from partCount to 3/2",
    [``not_bigPartVertexBound, ``anti458_facts, ``VertexCount, ``partCount], []⟩,
  ⟨"min/max in-degree deletion game when every part is at least 2t",
    [``SmallPartBound, ``BigPartBound, ``threeHalves_of_parts], []⟩,
  ⟨"pure or min/max-in-degree deletion game for SmallPartBound",
    [``not_pureThreeHalves, ``pure_7_11_14, ``pureBound, ``SmallPartBound], []⟩,
  ⟨"edge-count-consistent adversary for the memoryless deletion game",
    [``pure_7_11_14, ``SmallPartBound], []⟩ ]

-- Every row cites at least one declaration, every `wall` row names a reopen `Prop`, and every
-- link belongs to a row.
#guard register.all fun h =>
  mazeLinks.any (fun l => l.row == h.name && !l.decls.isEmpty) &&
    (h.verdict != .wall || mazeLinks.any (fun l => l.row == h.name && !l.reopen.isEmpty))
#guard mazeLinks.all fun l => register.any (·.name == l.row)

end Maze

end LeanFormalizations.BesTriangles
