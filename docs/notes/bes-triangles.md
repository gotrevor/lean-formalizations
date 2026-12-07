# Bollobás–Erdős–Szemerédi triangles: reduction to oriented clusters

*Written by Claude at Trevor Morris's direction.*

**Status: work in progress.  The development carries 36 disclosed `sorry`s, listed at the end.**  The reduction `bes_eq_two_cDir` is proved in Lean from two lemmas (`glue`, `dir_split`) that are stated with English proofs and are `sorry`s.  Nothing here claims the value of `f(n,t)`.

Bollobás, Erdős and Szemerédi (1975): `f(n,t)` is the least number of triangles in a tripartite graph with `n` vertices per part and minimum degree at least `n + t`.  Fang and Xu (arXiv:2609.20590) give `12/5 t³ ≤ f(n,t) ≤ (1+√5)t³ + O(t²)`.

Lean: `src/LeanFormalizations/Combinatorics/BesTriangles/`, namespace `LeanFormalizations.BesTriangles`.  Instruments: `scripts/bes-triangles/` (tests: `uv run --with pytest --with ortools --with numpy --with scipy pytest scripts/bes-triangles/tests`).

## Results

- `bes_eq_two_cDir`: for large `n`, `f(n,t) = 2·c_dir(t)`, where `c_dir` is the least triangle count of an oriented cyclic cluster.  Proved from `glue` (the construction) and `dir_split` (an oriented form of Fang–Xu's Lemma 3.2), which are `sorry`s with English proofs.
- `not_clusterConjectureAny`: anti-oriented clusters are cheaper (`anti234`: 12 < 15), so a lower bound that ignores orientation cannot exceed `3t³`.
- `universal_lower`, `universal_dir_ge_fxMin` (stated, `sorry`, English proofs in the docstrings): if one part is complete to both others, the cluster costs at least `fxMin`.  `free_padding` (stated, `sorry`) shows how optimal clusters are a core plus triangle-free padding.
- `not_meetSConjecture` (proved): the triangles meeting Fang–Xu's top-`t` sets can be exactly `t³` on an oriented cluster (`w464`), so a first-layer count cannot reach `fxMin`.
- `partCover`, `partCount` (proved by hand, `sorry` in Lean): an integer triangle-cover bound and `τ ≥ t₀t₁t₂` under per-part slack; the latter reproves `τ ≥ t³` for every cluster.
- Open crux: `CDirEqFx`, i.e. `c_dir(t) = fxMin(t)`, which would make the Fang–Xu construction exactly optimal.  Its asymptotic forms are `DirClusterAsymptotic` (`φt³`) and `AnyClusterAsymptotic` (`(3/2)t³`, which would give `f ≥ 3t³`).  The state of the crux is below, and closed routes are in `Maze.lean`.

Finite witnesses (`anti234`, `w464`, `psiW`, …) are checked by `native_decide`, which trusts the compiler as well as the kernel (each use adds a `…native_decide.ax_…` axiom to the footprint).  Statements marked *believed* or *proved by hand* in the docstrings are `sorry`s in Lean.

## Instruments

`exact.py` (small `n`), `cluster.py` / `scan_cluster.py` (exact clusters), `pattern.py` / `enum_patterns.py` / `split.py` (the `n → ∞` reduced model), and `graphs.py` (an independent explicit-graph checker).  `continuous.py` is the `k`-class graphon search, `lp_relax.py` / `lp_edge.py` / `scan_lp.py` are type-level LP lower bounds, and `meetS.py` checks the top-`t` first layer.

## The crux: oriented clusters cost at least Fang–Xu

**Target** (`CDirEqFx`, and its asymptotic form `DirClusterAsymptotic`): every oriented cyclic cluster
(`|V₁| ≥ |V₀| + t`) has at least `fxMin t ≈ φt³` triangles.  With `bes_eq_two_cDir` this makes the
Fang–Xu construction optimal, giving `f(n,t) = 2·fxMin t` for large `n`.

### Difficulty check

- **Implications** (Lean statements; those listed as `sorry` at the end have English proofs only).  `bes_eq_two_cDir` reduces BES to `c_dir` (from `glue` and `dir_split`,
  which have English proofs).  `universal_lower` and `universal_dir_ge_fxMin` settle the case where a
  part is complete to both others.  `free_padding` and `inClosed_isClusterOn` describe how optimal
  clusters are assembled.
- **Unproved premise.**  The reduction from an arbitrary oriented cluster to the universal-part case.
- **Mechanism.**  None known.  Fang–Xu's own induction (delete the top-`t` sets, recurse with
  `t' = ηt`) gives `6/5` and does not see orientation.  Its first layer is tight even for oriented
  clusters (`not_meetSConjecture`).

### What the optima look like

The k-class graphon search (`scripts/bes-triangles/continuous.py`, quasi-random densities between classes)
finds:
- oriented minimum `φ` for `k = 1, 2, 3, 4`;
- anti minimum `3/2` for `k = 1, 2, 3`.

Every optimum it returns is a **core plus free padding**.  The core is the Fang–Xu live triple
`(φ, φ², 1)·t`, in some rotation: the `φ` part complete to the other two, and density `1/φ²`
between the `φ²` part and the `1` part.  The padding is triangle-free classes that only adjust the
part sizes.

`free_padding` is the exact mechanism, and it needs the core to be oriented: an anti core has no part
that can absorb the padding, so anti clusters do not pad into oriented ones for free.  The exact
`(5,7,5)` optimum at `t = 2` is the `(5,2,3)` core padded with `d₁ = 5`, `d₂ = 2`
(`scripts/bes-triangles/tests/test_bes.py::test_free_padding_rebuilds_c575`).

**Structure for a proof.**
- A triangle is a directed 3-cycle, so `τ` is the sum over strong components.
- The components, taken in a topological order, are *generalized* clusters: part `i` has
  requirement `t + |E_{i+1}| − |E_{i−1}|`, where `E` is the union of the earlier components.  The
  requirements always sum to `3t` (`inClosed_isClusterOn`).
- A natural intermediate claim is that `c_dir` is attained by a strongly connected oriented
  cluster.  It is open.

### Closed routes (`Maze.lean`)

- **Unoriented bound**: capped at `3t³` by the anti family.
- **Top-`t` meet count**: `w464` has only `t³` triangles meeting `S`.
- **Type-level LPs** (`lp_relax.py`, `lp_edge.py`).
  - Both are valid lower bounds.
  - The edge-type LP is exact on small cells, but drops to 8 at `(8,10,8)`, where Fang–Xu prove
    `≥ 10`.
  - A local LP on degree types cannot see which vertices are disjoint.

### Inequalities that are tight on both extremals

- Fang–Xu (4.2): `τ(uv) ≥ t + m(u) − m(v)`.
- `triangle_arc_load`: every triangle's three edges carry `≥ 3t`, and every closed walk `W` carries
  `≥ t|W|`.
- Hence `τ ≥ t|f| / max_T f(T)` for any circulation `f`, which is tight on the Fang–Xu cluster with
  class-constant weights.

Since these inequalities are tight on the anti family too, any proof built on them has to bring the
sizes in through the orientation.

### The 3/2 lane (unoriented): a chain of relaxations

Target: `AnyClusterAsymptotic`, every `t`-unbalanced cluster has `τ ≥ (3/2 − o(1))t³`.  With Fang–Xu's
partition lemma this gives `f ≥ 3t³`, up from `12/5`.  The anti family attains it, and orientation
plays no role.

The chain, each a lower bound for the previous (`Circulation.lean`):

| quantity | what it sees | status |
|---|---|---|
| `τ` | the graph | target |
| `Φ` (`phi`) | the triangle hypergraph: least fractional cycle cover; dual is circulations with `f(T) ≤ 1` | `phi_le_triangles`; continuous min exactly 3/2 (k ≤ 3), t = 2 min 12 |
| `Ψ₄` | which arcs lie in triangles + per-vertex loads | equals `Φ` on every blow-up tested |
| `Ψ₅` | digraph, degrees, a potential only | `cover_ge_vsum`; continuous min exactly 3/2 (k ≤ 3), t = 2 min 12; equals `Φ` on blow-ups |
| `Ψ` | per-class arc sums | **refuted**: `not_psiBoundAt_five`; graphons reach 3/√5 and 6√3 − 9 |

**Conjecture in play:** `PsiVertexConjecture`.  For every potential `p`, some part has
`Σ_{x ∈ Vᵢ} max(inₓ, outₓ) ≥ (3/2)t³`.  The wiring `triangles_ge_of_psiVertex` turns it into
`τ ≥ (3/2)t³` exactly.

**Mechanism to find.**  The dual of `Ψ₅` is a capacitated circulation.
- Each vertex of `Vᵢ` splits `λᵢ` (with `Σ λ = 1`) into `αₓ + βₓ`.
- Arc `u → v` has capacity `α_v + β_u`.
- The goal is one such circulation with `|f| ≥ (3/2)t²`, built from the cluster structure.

On the anti family, a stationary random-walk circulation with `λᵢ = max_{u ∈ Vᵢ} π(u)/o(u)` is
tight.  `Ψ` differs from `Ψ₅` only in that `Ψ` forces class-constant capacities; the per-vertex split
is exactly the freedom that defeats `psiW`.

### Hunting the dual (2026-10-06)

`scripts/bes-triangles/psi5_dual.py` prints optimal `(λ, α, β, f)` per vertex.
- **Patterns.**  Every arc carries flow at capacity, `f(u → v) = α_v + β_u`, on all small optima.
  One class gets `λ ≈ 0`, and in the minimisers it is the class complete to both others.
- **Fixed local split rules die** (Maze row "fixed local in/out split for the Ψ₅ dual").
  - half, harmonic `α = λ·o/deg`, smaller-side-only;
  - forward/backward random-walk circulations (`walk_bound.py`, killed by `walkW`).
  - The optimal splits are global.
- **Surviving strengthening:** `TwoClassConjecture` (`TwoClass.lean`).  Some single class `U` can be
  ignored for every potential at once (`λ_U = 0`).
  - It implies `PsiVertexConjecture` (`psiVertex_of_twoClass`, proved).
  - Evidence: t = 2 scan minimum 12; graphon minimum exactly 3/2 for `k ≤ 3` in both orientations; psiW
    192.6.
  - `U` is not a size rule.  Dropping the smallest part fails (`not_dropSmallestZ`, `dropW` at t = 4),
    and so does dropping the largest (psiW).
- **Rule for `U`: the densest class** (`TwoClassDense`).  Drop the class with the largest incident arc
  density.
  - Annealing gives minimum exactly `(3/2)t³` at `t = 2, 3, 4`, and the `k = 2` graphons give exactly
    3/2 with each `U` forced densest.
  - It picks the surviving class on both psiW and dropW.
  - Wiring to `TwoClassConjecture`: `twoClass_of_dense`.
- **Proof shape this suggests.**  `U`'s vertices are free relays.  An arc into `U` is paid by its
  tail's `β`, an arc out of `U` by its head's `α`.  So the job is a flow on the bipartite graph `B`
  between the other two classes, routed through `U`, and the universal case is exact this way
  (`K(2,2,4)`).  `universal_dropBound` states the universal case.  Biregular `B` is done by hand:
`|g| = b·e(B)/(b + d + e)`, which is `≥ t²/2` iff `c ≥ 2t` at `a = b = t`.
- **Next:** irregular `B` in the universal case, then routing through a non-universal densest `U`.
  That routing is a transport problem through `U`, with arc caps `β_x` (in) and `α_z` (out).

### The uniform form (2026-10-06, later)

`UniformVertexConjecture` (`TwoClass.lean`): `Σ_{x ∈ V} max(inₓ, outₓ) ≥ (9/2)t³` for every potential.
It implies `PsiVertexConjecture` (`psiVertex_of_uniform`, proved).
- **Evidence.**  The t = 2, 3 scans and the graphons with `k ≤ 3` all have minimum exactly the target,
  at `K(t, t, 2t)`.  On every control it equals the max-over-classes `Ψ₅`.
- **Dual.**  Every vertex has a unit budget `α + β ≤ 1`, arc `u → v` has capacity `α_v + β_u`, and the
  claim is a circulation with `|f| ≥ (9/2)t²`.
- **Complete tripartite.**  Class-constant flows give exactly `9t·n₀n₁n₂/(n₀ + n₁ + n₂)`.  For a
  general cluster, the class-constant analogue is the old helper `Σ t²/eᵢ ≤ 2`, which conservation
  breaks.
- **Energy.**  The gradient of `E(p) = ½Σ(t + p_u − p_v)₊²` is `out − in`, so balanced potentials
  minimise `E`.  The optima of the tight examples are balanced, but `argmin E` is not always
  `argmin F`: the gap is up to 2.85 at t = 3.
- **Circulation shapes** (`shape_bound.py`).
  - Single shapes die: balancing on `balW`; every single shape on psiW.
  - The nonnegative combination of balancing and the forward and backward walks, with LP-chosen splits,
    hits the target exactly at t = 2, 3, 4 and survives psiW and dropW.
- **Open: the split rule.**  For a fixed `f`, the needed budget is
  `κ(f) = min max_x(αₓ + βₓ)` subject to `α_v + β_u ≥ f(uv)`, and the bound is `t|f|/κ(f)`.

### The Laplacian dual (2026-10-06, later still)

Since `α + β = 1` can be assumed, the uniform dual is `max_{θ ∈ [0,1]^V}` of the max circulation under
capacities `1 + θ_v − θ_u`.
- **Saturating every arc.**  `f = 1 + θ_v − θ_u` is a circulation iff `Lθ = o − io`, where `L` is the
  undirected Laplacian of each strong component.  Then `|f| = e − dᵀL⁺d = ‖Π_Z 𝟙‖²`, the cycle-space
  projection of the all-ones arc vector.
- **Exactness.**  It reproduces the LP dual exactly on anti234, `K(2,2,4)` and fx.  It is valid when
  `θ`'s range is at most 1 (`uniform_of_thDual`).
- **`SpectralConjecture`: `‖Π_Z 𝟙‖² ≥ (9/2)t²`.**  Annealing directly against it at t = 2, 3, 4 gives
  minimum exactly the target, always at range 1/2.
- **Range above 1** occurs only away from the extremals (≥ 12% above target).  Clipping `θ` to a unit
  window plus a max circulation clears all 287 scan clusters.
- **What a proof needs.**
  - (A) One real circulation `c` with `(Σc)² ≥ (9/2)t² Σc²`.  This is linear algebra, with no
    potentials.
  - (B) A range bound, or a clipping loss bound, away from the extremals.
- **Graphons** (`continuous_spec.py`): minimum exactly 9/2 for `k ≤ 3`, both orientations.
  - At `k = 1` the value is `9/Σ 1/Wᵢ`, so `k = 1` is exactly the old helper `Σ t²/eᵢ ≤ 2`
    (`ClassLevelHelper`, a 6-variable real inequality).
  - The balanced sibling dips below (40 < 40.5 at `(4,4,4)`, t = 3).
- **Triangle circulation.**  `c = τ(·)` attains the optimum at both extremals (`Σ τ(a)² = 2τ²/t²`).

### Arc codegrees: a direct route (2026-10-06)

Lean: `ArcCodegree.lean`.  The cluster condition gives `τ(u→v) + in(v) ≥ t + in(u)` on every arc
(`cod01_ge` etc.).  Around a triangle the in-degrees cancel, so `Σ_{a∈T} τ(a) ≥ 3t`
(`triangle_cod_sum_ge`, proved from the arc bounds).  Any triangle with `t² S(T) ≤ 2τ` therefore
gives `τ ≥ 3t³/2` (`triangles_ge_of_minTriangle`, proved), with no LP chain.

- Averaging over all triangles (`TriCirculationBound`, equivalently the triangle circulation as
  the spectral certificate) is refuted by `triW` at `t = 6` (`not_triCirculationBound`).
- The minimum triangle (`MinTriangleConjecture`) survives every scan and anneal at `t = 2, 3, 4`,
  with minimum exactly 1, and it is tight on `K(t,t,2t)` and `anti234`.  The balanced sibling fails
  (`K(t,t,t)` gives 2/3).
- `ClassLevelHelper` (the `k = 1` spectral case) is settled by hand through `DecoupledClassBound`.
  Each `Wᵢ` has its own lower bound, and the coupling is not needed.

- **HarmonicTriangleConjecture**: `Σ_T 1/S(T) ≥ t²/2`.  It implies MinTriangle by averaging.  At
  `k = 1` it *is* `ClassLevelHelper`.  It survives everything, including the `k = 2, 3` graphons
  (minimum 1 to 1e-11), which is where the averaged version died.  `y_T = 1/S(T)` is a fractional
  triangle packing (each arc has load `Σ_{T∋a} 1/S(T) ≤ 1`), so the claim is that this canonical
  packing has size at least `t²/2`.

- **Local forms.**  Each triangle has one vertex per part, so HarmonicTriangle sums over any part.
  Per-vertex versions die on sinks (`locW`), on low-triangle vertices (`liveW`) and on degree
  surrogates (`degW`).  The survivor is `LinkLocalConjecture`: *some* vertex `u` has
  `t² Σ_{T∋u} S(T) ≤ 2 L(u) τ(u)`, where `L(u) ≤ τ` is 2-local.  It is exact on finite clusters and
  on `k ≤ 3` graphons.  The every-vertex choice "part before the largest" dies on a private gadget
  (`gadW`), so the open question is *which* vertex.

- **Which vertex.**  The max-`L` rule dies on graphons (`not_linkMaxLRuleV0`).  A vertex of a
  min-`S` triangle survives everything (`LinkMinSRule`: finite scans, anneals, `gadW`, `k ≤ 3`
  graphons, all exactly 1).  But minimality only gives `Σ_{T∋u} S ≥ τ(u) S*`, which is the wrong
  direction, so the rule locates the vertex without supplying a proof.

- **Lifting the `k = 1` proof is closed.**  At `k = 1` the harmonic sum is `1/Σ 1/eᵢ`, and the degree
  bounds `eᵢ ≥ Lᵢ` finish it.  Every lift dies:
  - live-arc counts, `not_harmonicLiveEdge`;
  - average codegrees over all arcs, which padding dilutes, `not_avgTriangle`;
  - the size-only constant `τ Σ 1/Lᵢ`, `not_sumDecoupledTriangle` (`19/28`);
  - class-merging symmetrisation of `k = 2` graphons, `not_mergeMonotoneK2`, where every part's
    merge can raise `harm`.

  The `k = 1` slack does not pass to triangles, so a proof must see the actual codegree structure
  below the part-pair level.

- **Reading the tight set.**  Both extremal families make every triangle equivalent: anti has all degree
  constraints tight and `S = 3t`, while `K(t,t,2t)` has `S = 4t`.  So a certificate has to average.
  Uniform averaging dies on `triW`.  Averaging over *live* objects is fragile under sprinkling: a vertex
  `z′` with `Vᵢ₊₁ → z′ → Vᵢ` keeps every cluster condition and makes every arc of pair `i` live at
  large `S` (`sprW`, `t = 8`).  The smallest-part, pooled and vertex forms all die.  The survivor is
  `BestPartArcAvg`: *some* pair's live-arc average works, exact on finite clusters and on `k ≤ 4`
  graphons.  It has no proof route yet.
  HarmonicTriangle's weights `1/S(T)` are already the sprinkle-robust averaging: sprinkled triangles
  have large `S` and get small weight, so `sprW` passes at 1.37.  Further averaging formulas (such as a
  `τ(a)^θ` interpolation) add no proof step that the harmonic form lacks, so the lane returns to
  proving HarmonicTriangle.

- **The packing LP.**  `y_T = 1/S(T)` is one point of `BudgetPacking`: a packing of size `≥ t²/2` and
  `S`-cost `≤ τ`.  That LP sits between Harmonic and MinTriangle, is exact on finite clusters and on
  `k ≤ 4` graphons, and has a dual certificate.  Its `λ = 0` face, the fractional cover bound
  (`FracCoverT2`, `τ* ≥ t²`), holds with factor-2 headroom over what Harmonic gives.  The explicit
  packing `1/max_{a∈T} τ(a)` already attains it (`MaxHarmonic`): its `k = 1` case is `min eᵢ ≥ t²`,
  and it equals `τ*` on every witness.  Splitting MinTriangle as MaxHarmonic plus a cost share fails
  (`not_maxShare`); the joint `MaxBudget` survives.  Open: a proof of MaxHarmonic
  (assign each triangle to its heaviest arc, so the claim is `t²` arcs' worth of local maxima).
  The arc-local reduction through endpoint degrees dies on graphons (`not_pairArcBound`, 0.149).

- **The integer cover bound is proved (2026-10-10).**  Statement: every triangle cover of a tripartite
  graph whose `Vⱼ`-vertices have slack `deg − |V_{j+1}| ≥ tⱼ` has at least `min(t₀t₁, t₁t₂, t₂t₀)` arcs
  (`partCover`).  This gives `IntCoverT2` (`intCoverT2_of_partCover`).
  - The proof is a vertex-deletion induction on the potential `x = in-degree in G − F`.
    - Generic case: the per-part argmins telescope to `Σ ℓ ≥ t₀ + t₁ + t₂`.
    - Degenerate case: a vertex whose in-arcs are all deleted pays `tⱼ` and lowers only `t_{j+1}`.
  - Uniform `t` alone is not enough: `not_tripleLemma` (anti468) needs the per-part parameters.
  - No unbalance is used, so this cannot reach 3/2 by itself.
  - Next: does the induction run fractionally (`FracCoverT2`) or on counts (`PartCount`, `τ ≥ t₀t₁t₂`,
    exact on all `K(a,b,c)`, passes all data)?  Unbalance would then have to enter as an extra
    parameter.
- **PartCount is proved too (2026-10-10).**  `τ ≥ t₀t₁t₂` (`partCount`).  The argument picks a part whose
  in-degree surplus `eⱼ = min in − tⱼ` does not exceed its predecessor's, then deletes that part's
  in-degree argmin.  This reproves `τ ≥ t³` for every cluster, balanced ones included.
  - The per-vertex route from here to 3/2 is closed: `not_bigPartVertexBound` (anti458).
  - So unbalance has to enter through an average over a part (the harmonic/arc-sum territory), not
    through one vertex's minimum.
- **The deletion game splits the 3/2 bound by part size (2026-10-10).**  `partCount`'s induction becomes
  a finite game (`scripts/bes-triangles/deletion_game.py --max`).  Its moves are the in-degree argmin with the
  in-arc bound and the in-degree argmax with the out-arc bound.  Its value is a sound lower bound on `τ`.
  - It is exact on `K(t,t,t)`, `K(t,t,2t)`, every anti size, and the CP-SAT optima checked.
  - With some part below `2t` it certifies `τ ≥ (3/2)t³` at `t = 2` (sizes ≤ 10) and at `t = 3`
    (sizes ≤ 8).  `SmallPartBound` is the general claim.
  - With all parts ≥ 2t the game only gives `t³`, while the truth looks like `2t³` (`BigPartBound`).
  - `threeHalves_of_parts` wires the two regimes into 3/2.
  - Next: a closed-form potential for the small-part game (general `t`), and an edge-count argument for big
    parts.
  - Trap: clipping negative slack bounds at 0 made the game unsound (it claimed 18 > 16 at `(4,4,6)`).
    `test_deletion_game_sound_on_explicit_graphs` guards it.
- **Pure strategy, and its limit (2026-10-10).**  Deleting one part entirely is provably worth
  `nⱼ · pureGain` triangles (`pureBound`; the step index cancels from the out-arc bound).
  - It equals the full game wherever a part is below `2t` (t = 2, 3).  It certifies 3/2 up to sizes
    ≈ 2.7t for t ≤ 6.
  - It fails at `(7,11,14)`, t = 4: pure 77 (`not_pureThreeHalves`), full game 94 < 96.  CP-SAT finds
    112 there, with a proven lower bound of 89.
  - The game's adversary forgets too much at mid sizes.
- **The memory game (2026-10-10).**  The memoryless adversary's cheat is temporal.  At (4,6,8), t = 2,
  after a V2 deletion it lowers V1's max in-degree, although V1's in-degrees count V0 and are frozen.
  - Aggregate edge counts don't help: `--edge` leaves (7,11,14) at 94.
  - Carrying (m, M) with only real transitions does (`deletion_game.VMem`, `memscan`).  The rules:
    V_{j−1} is frozen, V_j loses an extreme, and V_{j+1}'s extremes drop by 0 or 1.
  - (7,11,14), t = 4: value 112, equal to CP-SAT's graph, so the minimum there is exactly 1.75t³.
    Replayed on that graph, the gain formulas collect every τ(v) exactly (`game_on_graph.py`).
  - It certifies 3/2 at every unbalanced size ≤ 9 at t = 3, and at t = 2 at sizes ≤ 10 whenever the
    smallest part is < 3t.
  - It fails once every part is ≥ 3t: at (6,6,8), t = 2, it gives 10 while CP-SAT finds 16.  So
    BigPartBound still needs its own argument.
  - Next: a closed-form potential for the memory game on small-part sizes (general t), or a t = 4
    small-part scan for more evidence first.

## Disclosed `sorry`s

36 declarations are `sorry`.  Each docstring says whether it is believed on computational evidence, has an English proof, or was proved by hand.

| File | Declarations that are `sorry` |
|---|---|
| `AntiCluster.lean` | `anti_family` |
| `ArcCodegree.lean` | `cod01_ge`, `cod12_ge`, `cod20_ge`, `minTriangle_of_harmonic`, `minTriangle_of_linkLocal`, `not_linkMaxLRuleV0`, `linkLocal_of_minSRule`, `not_mergeMonotoneK2`, `minTriangle_of_arcAvgSmallest`, `not_vertexAvgSmallest`, `minTriangle_of_bestPartArcAvg`, `not_vertexAvgBest`, `budgetPacking_of_harmonic`, `minTriangle_of_budgetPacking`, `fracCoverT2_of_maxHarmonic`, `minTriangle_of_maxBudget`, `not_pairArcBound`, `partCover`, `partCount`, `pureBound` |
| `Circulation.lean` | `phi_le_triangles`, `cover_ge_vsum`, `triangles_ge_of_psiVertex` |
| `Conjectures.lean` | `glue` |
| `Reduction.lean` | `dir_split` |
| `TwoClass.lean` | `twoClass_of_dense`, `universal_dropBound`, `uniform_of_thDual`, `decoupledClassBound`, `classLevel_of_decoupled` |
| `Universal.lean` | `universal_lower`, `universal_dir_ge_fxMin`, `triangle_arc_load`, `free_padding`, `inClosed_isClusterOn` |

`#print axioms`, verified 2026-12-07 (Lean 4.36.0, Mathlib v4.36.0):

| Declaration | Axioms |
|---|---|
| `bes_eq_two_cDir` | `propext`, `Classical.choice`, `Quot.sound`, **`sorryAx`** (from `glue`, `dir_split`) |
| `not_clusterConjectureAny` | `propext`, `Classical.choice`, `Quot.sound` |
| `not_meetSConjecture` | `propext`, `Classical.choice`, `Quot.sound` |
| `universal_lower`, `universal_dir_ge_fxMin`, `free_padding` | `propext`, `Classical.choice`, `Quot.sound`, **`sorryAx`** (each is itself a `sorry`) |
| `partCover`, `partCount` | `propext`, `Classical.choice`, `Quot.sound`, **`sorryAx`** (proved by hand, not yet in Lean) |

