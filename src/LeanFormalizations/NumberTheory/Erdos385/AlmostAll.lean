/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Literature.Erdos385AlmostAll
import LeanFormalizations.NumberTheory.Erdos385.Graph

/-!
# Erdős #385: `F(n) ≥ n + (1 − δ)√n` for almost all `n` (phase E3)

Headline `almost_all_F385`: for every `δ ∈ (0, 1/4)`,
`#{n ≤ X : F(n) < n + (1 − δ)√n} = o(X)`, i.e. the graph node `AlmostAllF385`, from four literature
Props (`Literature/Erdos385AlmostAll.lean`).  Since `F(n) < n + √n` always, this gives
`F(n) = n + (1 + o(1))√n` off a density-zero set, sharper than Tao's `n^{1/2+o(1)}` remark (blog,
2024-08-19).  It says nothing about #385(i)/(ii) for every `n`: a variance bound controls measure only.

Route scaffolding (not a deliverable): `PROOF-ERDOS-385-ALMOST-ALL.md` on `main`, with the referee
section and the revision.  Lean parameters follow its §1 "Lean note": `T₀ = exp(κ (log Z)^{1/10})`
because the pinned PNT+ proves only `MediumPNT`; this keeps `o(X)` and weakens the rate to
`exp(−c (log Z)^{1/10})`.

## Frozen statements (do not edit; prove them)

Nodes and edges:
* `ShortIntervalPNT` (node) and `shortIntervalPNT_of_mediumPNT` (edge from `MediumPNTStatement`);
  control `not_shortIntervalPNTUnitWindow` (the lower limit on `H` is load-bearing).
* `SmoothPrimeSumVK` (node, the PROOF file's Lemma VK) and `smoothPrimeSumVK_of_VKZ` (edge from
  `VKZeroFreeLogDeriv`); control `not_smoothPrimeSumVKMRNorm_of_VK` (MR16's main-term normalisation is
  wrong under the standard Mellin transform).

Wiring (PROOF section in brackets):
* W0 `exists_admissible`: a smooth cutoff `g` with the §2 support and plateau exists.
* W1 `witness_margin` [Lemma 1]: a balanced semiprime witness in `[n − h, n − 1]` gives the margin.
* W2 `card_badWindow_le` [Lemma 2 + Chebyshev, §7]: the bad `n` in a window are at most
  `2 X D / μ²` once the long average is `≥ μ`.
* W2′ `longAverage_lower` [Lemma 3]: the long average is `≥ c₁ δ / log² Z`.
* W3 `variance_small` [Lemmas 4, 5, Prop 6]: `D ≤ C exp(−(κ/2)(log Z)^{1/10})`.
* Headline `almost_all_F385` [§7 covering].

## Route

* W1: `a_m ≠ 0` ⇒ `m = pq`, `p ≤ (1 − δ/4)√Z < √Z ≤ q`, so `m` is composite with `minFac m = p ≥
  (1 − δ/2)√Z`; then `F(n) ≥ m + p ≥ n − h + p ≥ n + (1 − 3δ/4)√Z ≥ n + (1 − δ)√n` using
  `√(1 + δ/2) ≤ 1 + δ/4`.
* W2: for bad `n` and `x ∈ [n − h, n − h/2]`, `[x, x + h₁] ⊂ [n − h, n − 1]`, so `S₁(x) = 0` by W1;
  those `x` lie in `[Z, (1 + δ/2)Z] ⊂ [X, 2X]`, where the integrand of `D` is then `≥ μ²`.
* W2′: the `q`-count is `π(x/p + h₂/p) − π(x/p)`; `ShortIntervalPNT` applies because
  `h₂/p ≥ y / (4T₀³)` and `κ` is small against its `c`; Mertens on `p/√Z ∈ [1 − 7δ/16, 1 − 5δ/16]`.
* W3: `A = PQ / log Z` (unique representation).  `MR16Lemma14` with `|a_m| ≤ 1/2`; middle term
  `≤ sup|P|² ∫|Q|²` with `sup_{T₀ ≤ |t| ≤ 8X} |P(1+it)| ≪ 1/T₀ + exp(−(log Z)^{1/3−ε})` from
  `SmoothPrimeSumVK` (P = √Z, T = 16Z) and `∫|Q|² ≪ (U + √Z)/(√Z log Z)` from `MontgomeryVaughanMVT`;
  the tail via the MVT on `A` itself.  The `1/T₀` term dominates.
* Headline: `κ = min(κ₀, 1)`, `μ = c₁ δ / log² Z`; W2 gives `#B_Z ≪ Z log⁴ Z exp(−(κ/2)(log Z)^{1/10})`
  per window; windows `Z_{j+1} = (1 + δ/4) Z_j` cover `[Z₀ + h, ∞)`; sum.
-/

open Real Filter MeasureTheory Complex
open scoped Chebyshev

namespace LeanFormalizations.Erdos385

open LeanFormalizations.Literature

/-! ## Nodes fed by the literature Props -/

/-- **Short-interval PNT** (DOOR Prop 4, Lean form): for some `c > 0`, every `y ≥ y₀` and
`y exp(−c (log y)^{1/10}) ≤ H ≤ y` give `π(y + H) − π(y) ≥ H / (2 log 2y)`. -/
def ShortIntervalPNT : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ y₀ : ℝ, ∀ y H : ℝ, y₀ ≤ y →
    y * Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)) ≤ H → H ≤ y →
    H / (2 * Real.log (2 * y)) ≤
      (Nat.primeCounting ⌊y + H⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊

/-- **Control 4 (wrong transcription): any window `H ≥ 1`.**  False: `y = k! + 1`, `H = 1` has
`π(k! + 2) − π(k! + 1) = 0` (`k! + 2` is even), against a positive left side. -/
def ShortIntervalPNTUnitWindow : Prop :=
  ∃ y₀ : ℝ, ∀ y H : ℝ, y₀ ≤ y → 1 ≤ H → H ≤ y →
    H / (2 * Real.log (2 * y)) ≤
      (Nat.primeCounting ⌊y + H⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊

theorem theta_sub_le_primeCounting_sub {a b : ℕ} (hab : a ≤ b) :
    θ b - θ a ≤ ((Nat.primeCounting b : ℝ) - Nat.primeCounting a) * Real.log b := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hab, hp.2⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting]
  rw [← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' := (Finset.mem_sdiff.1 hp).1
  have := Nat.le_of_mem_primesLE hp'
  have := (Nat.prime_of_mem_primesLE hp').pos
  exact Real.log_le_log (by exact_mod_cast this) (by exact_mod_cast ‹p ≤ b›)


/-- The eventual size facts behind `shortIntervalPNT_of_mediumPNT`. -/
theorem shortIntervalPNT_eventually (c K : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ 12 * K ≤ Real.exp (c / 2 * Real.log y ^ ((1 : ℝ) / 10)) ∧
      Real.exp (c / 2 * Real.log y ^ ((1 : ℝ) / 10)) ≤ y ^ ((1 : ℝ) / 8) ∧
      Real.log (2 * y) ≤ 2 * y ^ ((1 : ℝ) / 8) ∧ 32 ≤ y ^ ((1 : ℝ) / 4) := by
  have hL : Tendsto (fun y : ℝ => Real.log y ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hL9 : Tendsto (fun y : ℝ => Real.log y ^ ((9 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hE : Tendsto (fun y : ℝ => Real.exp (c / 2 * Real.log y ^ ((1 : ℝ) / 10))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hL.const_mul_atTop (by positivity))
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have h2y : Tendsto (fun y : ℝ => 2 * y) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hE.eventually_ge_atTop (12 * K),
    hL9.eventually_ge_atTop (4 * c), h2y.eventually hlog,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 32,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with y hy1 hK h9 hl h32 hlpos
  refine ⟨hy1, hK, ?_, ?_, h32⟩
  · have hy0 : 0 < y := by linarith
    rw [Real.rpow_def_of_pos hy0]
    apply Real.exp_le_exp.2
    have hsplit : Real.log y ^ ((1 : ℝ) / 10) * Real.log y ^ ((9 : ℝ) / 10) = Real.log y := by
      rw [← Real.rpow_add hlpos]; norm_num
    have : 0 ≤ Real.log y ^ ((1 : ℝ) / 10) := by positivity
    nlinarith
  · have hy0 : 0 < y := by linarith
    simp only [Real.norm_eq_abs, one_mul] at hl
    rw [abs_of_pos (Real.log_pos (by linarith)), abs_of_pos (by positivity),
      Real.mul_rpow (by norm_num) hy0.le] at hl
    have : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have : 0 ≤ y ^ ((1 : ℝ) / 8) := by positivity
    nlinarith

/-- **Edge: `MediumPNT` ⇒ short-interval PNT.**  Difference `ψ(y + H) − ψ(y)`, discard prime powers
(`O(√y log y)`), partial summation; `c = c'/2`. -/
theorem shortIntervalPNT_of_mediumPNT (h : MediumPNTStatement) : ShortIntervalPNT := by
  obtain ⟨c, hc, hO⟩ := h
  obtain ⟨K, hK, hKw⟩ := hO.exists_pos
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 hKw.bound
  obtain ⟨y₂, hy₂⟩ := eventually_atTop.1 (shortIntervalPNT_eventually c K hc)
  refine ⟨c / 2, by positivity, max (max x₁ 0) y₂, fun y H hy hH hHy => ?_⟩
  obtain ⟨hy1, hKe, he8, hlog, h32⟩ := hy₂ y (le_of_max_le_right hy)
  have hyx : x₁ ≤ y := (le_max_left _ _).trans (le_of_max_le_left hy)
  have hy0 : 0 < y := by linarith
  set L := Real.log y ^ ((1 : ℝ) / 10) with hLdef
  set e := Real.exp (c / 2 * L) with hedef
  set f := Real.exp (-(c / 2) * L) with hfdef
  have hfe : f * e = 1 := by rw [hfdef, hedef, ← Real.exp_add]; simp
  have hf0 : 0 < f := Real.exp_pos _
  have he0 : 0 < e := Real.exp_pos _
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  have hyH : 0 < y + H := by linarith
  -- the MediumPNT error at y and y + H
  have hL' : L ≤ Real.log (y + H) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow (Real.log_nonneg hy1) (Real.log_le_log hy0 (by linarith)) (by norm_num)
  have hEE : Real.exp (-c * Real.log (y + H) ^ ((1 : ℝ) / 10)) ≤ f * f := by
    rw [hfdef, ← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  have hEy : Real.exp (-c * L) = f * f := by rw [hfdef, ← Real.exp_add]; ring_nf
  have b1 := hx₁ (y + H) (by linarith)
  have b2 := hx₁ y hyx
  simp only [Pi.sub_apply, id, Real.norm_eq_abs] at b1 b2
  rw [abs_of_pos (by positivity : 0 < (y + H) * Real.exp (-c * Real.log (y + H) ^ ((1 : ℝ) / 10)))]
    at b1
  rw [abs_of_pos (by positivity : 0 < y * Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)))] at b2
  rw [← hLdef, hEy] at b2
  have hψ1 : (y + H) - K * (2 * y) * (f * f) ≤ ψ (y + H) := by
    have := (abs_le.1 b1).1
    have : K * ((y + H) * Real.exp (-c * Real.log (y + H) ^ ((1 : ℝ) / 10))) ≤
        K * (2 * y) * (f * f) := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hK.le
      exact mul_le_mul (by linarith) hEE (by positivity) (by positivity)
    linarith
  have hψ2 : ψ y ≤ y + K * y * (f * f) := by have := (abs_le.1 b2).2; linarith
  have hθ1 : ψ (y + H) - 2 * √(y + H) * Real.log (y + H) ≤ θ (y + H) := by
    have := Chebyshev.psi_sub_theta_le (show 1 ≤ y + H by linarith); linarith
  have hθ2 := Chebyshev.theta_le_psi y
  -- the prime-power and PNT errors are below H / 2
  have hsq : 2 * √(y + H) * Real.log (y + H) ≤ 2 * (2 * √y) * (2 * y ^ ((1 : ℝ) / 8)) := by
    have h1 : √(y + H) ≤ 2 * √y := by
      rw [show 2 * √y = √(4 * y) by rw [Real.sqrt_mul (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.log (y + H) ≤ 2 * y ^ ((1 : ℝ) / 8) :=
      (Real.log_le_log hyH (by linarith)).trans hlog
    have : 0 ≤ Real.log (y + H) := Real.log_nonneg (by linarith)
    have : 0 ≤ √(y + H) := Real.sqrt_nonneg _
    nlinarith
  have hr4 : y ^ ((1 : ℝ) / 4) = y ^ ((1 : ℝ) / 8) * y ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_add hy0]; norm_num
  have hs : √y = y ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]; norm_num
  have hyy : y = √y * √y := (Real.mul_self_sqrt hy0.le).symm
  have hA : 2 * (2 * √y) * (2 * y ^ ((1 : ℝ) / 8)) ≤ y * f / 4 := by
    -- multiply through by `e`
    have key : 32 * √y * y ^ ((1 : ℝ) / 8) * e ≤ y := by
      have h8 : 0 ≤ y ^ ((1 : ℝ) / 8) := by positivity
      have hsy : 0 ≤ √y := Real.sqrt_nonneg _
      calc 32 * √y * y ^ ((1 : ℝ) / 8) * e ≤ 32 * √y * y ^ ((1 : ℝ) / 8) * y ^ ((1 : ℝ) / 8) := by
            apply mul_le_mul_of_nonneg_left he8; positivity
        _ = 32 * √y * y ^ ((1 : ℝ) / 4) := by rw [hr4]; ring
        _ ≤ y ^ ((1 : ℝ) / 4) * √y * y ^ ((1 : ℝ) / 4) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 hsy); positivity
        _ = y := by
          rw [show y ^ ((1 : ℝ) / 4) * √y * y ^ ((1 : ℝ) / 4) =
            √y * (y ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 4)) by ring, ← hs, ← hyy]
    have : y * f / 4 = y * f * e / (4 * e) := by field_simp
    rw [this, le_div_iff₀ (by positivity), mul_assoc y f e, hfe]
    nlinarith
  have hB : K * (2 * y) * (f * f) + K * y * (f * f) ≤ y * f / 4 := by
    have h12 : 12 * K * f ≤ 1 := by
      rw [← hfe]; exact (mul_le_mul_of_nonneg_right hKe hf0.le).trans_eq (mul_comm e f)
    have h0 : 0 ≤ y * f := by positivity
    have := mul_le_mul_of_nonneg_right h12 h0
    have h3 : K * (2 * y) * (f * f) + K * y * (f * f) = (12 * K * f) * (y * f) / 4 := by ring
    rw [h3]; linarith
  have hyf : y * f ≤ H := by simpa [hfdef, neg_mul, neg_div] using hH
  have hθd : H / 2 ≤ θ (y + H) - θ y := by linarith
  -- convert to π
  rw [Chebyshev.theta_eq_theta_coe_floor (y + H), Chebyshev.theta_eq_theta_coe_floor y] at hθd
  have hfl : ⌊y⌋₊ ≤ ⌊y + H⌋₊ := Nat.floor_le_floor (by linarith)
  have hπ := theta_sub_le_primeCounting_sub hfl
  have hb1 : (1 : ℝ) ≤ ⌊y + H⌋₊ := by
    have : 1 ≤ ⌊y + H⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hblog : Real.log ⌊y + H⌋₊ ≤ Real.log (2 * y) :=
    Real.log_le_log (by linarith) ((Nat.floor_le hyH.le).trans (by linarith))
  have hπ0 : (0 : ℝ) ≤ (Nat.primeCounting ⌊y + H⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊ := by
    have := Nat.monotone_primeCounting hfl
    rw [sub_nonneg]; exact_mod_cast this
  have hl2 : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hblog hπ0
  linarith

theorem not_shortIntervalPNTUnitWindow : ¬ ShortIntervalPNTUnitWindow := by
  rintro ⟨y₀, hy⟩
  set N : ℕ := ⌈y₀⌉₊ + 1
  have hN : y₀ ≤ (N : ℝ) := by
    have := Nat.le_ceil y₀; simp only [N]; push_cast; linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have h := hy (2 * N + 1) 1 (by linarith) le_rfl (by linarith)
  have e1 : ⌊(2 * N + 1 : ℝ) + 1⌋₊ = 2 * N + 2 := by
    rw [show (2 * N + 1 : ℝ) + 1 = ((2 * N + 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have e2 : ⌊(2 * N + 1 : ℝ)⌋₊ = 2 * N + 1 := by
    rw [show (2 * N + 1 : ℝ) = ((2 * N + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hnp : ¬ (2 * N + 2).Prime := by
    intro hp
    have := hp.eq_one_or_self_of_dvd 2 ⟨N + 1, by ring⟩
    omega
  have e3 : Nat.primeCounting (2 * N + 2) = Nat.primeCounting (2 * N + 1) := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_succ (p := Nat.Prime) (n := 2 * N + 2), ite_eq_right hnp, add_zero]
  rw [e1, e2, e3, sub_self] at h
  have hpos : 0 < Real.log (2 * (2 * N + 1 : ℝ)) := Real.log_pos (by
    have : (0 : ℝ) ≤ N := by positivity
    linarith)
  have : (0 : ℝ) < 1 / (2 * Real.log (2 * (2 * N + 1 : ℝ))) := by positivity
  linarith

/-- **Lemma VK (smoothed twisted prime sums).**  For smooth `f` with compact support in `(0, ∞)`
and standard Mellin transform `mellin f s = ∫_0^∞ x^{s−1} f(x) dx`: for every `ε > 0` there is `C` with
`|∑ Λ(n) n^{−it} f(n/P) − mellin f (1 − it) P^{1−it}| ≤ C (P exp(−log P / (log T)^{2/3+ε}) log T + 1)`
for all `P ≥ 2`, `T ≥ 3`, `P ≤ T`, `|t| ≤ T/2`.  No factor `1/(1 − it)` in the main term
(`not_smoothPrimeSumVKMRNorm_of_VK`). -/
def SmoothPrimeSumVK : Prop :=
  ∀ f : ℝ → ℂ, (∀ k : ℕ, ContDiff ℝ k f) → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ P T t : ℝ, 2 ≤ P → 3 ≤ T → P ≤ T → |t| ≤ T / 2 →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) * f (n / P)) -
          mellin f (1 - t * I) * (P : ℂ) ^ (1 - t * I)‖ ≤
        C * (P * Real.exp (-(Real.log P / Real.log T ^ ((2 : ℝ) / 3 + ε))) * Real.log T + 1)

/-- **Control 3d (wrong transcription): MR16's main term `mellin f (1 − it) P^{1−it} / (1 − it)`**,
which belongs to a different normalisation of the transform.  False under the standard one: at
`t = 1`, `T = P`, with a nonnegative bump `f` near `1`, the discrepancy is `≍ P`. -/
def SmoothPrimeSumVKMRNorm : Prop :=
  ∀ f : ℝ → ℂ, (∀ k : ℕ, ContDiff ℝ k f) → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ P T t : ℝ, 2 ≤ P → 3 ≤ T → P ≤ T → |t| ≤ T / 2 →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) * f (n / P)) -
          mellin f (1 - t * I) * (P : ℂ) ^ (1 - t * I) / (1 - t * I)‖ ≤
        C * (P * Real.exp (-(Real.log P / Real.log T ^ ((2 : ℝ) / 3 + ε))) * Real.log T + 1)

/-! ### The crux: decomposition of `smoothPrimeSumVK_of_VKZ` -/

/-- The Euler operator `x f'(x)`; its Mellin transform is `−s · mellin f s`. -/
noncomputable def xDeriv (f : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) * deriv f x

/-- A Mellin integral of a function vanishing off `[a, b] ⊂ (0, ∞)` is an interval integral. -/
theorem mellin_eq_intervalIntegral {g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ x, g x ≠ 0 → a ≤ x ∧ x ≤ b) (s : ℂ) :
    mellin g s = ∫ x in (a / 2)..(b + 1), (x : ℂ) ^ (s - 1) * g x := by
  rw [mellin, intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc (a / 2) (b + 1)) measurableSet_Ioi
      (fun x hx => Set.mem_Ioi.mpr (show (0 : ℝ) < x by linarith [hx.1]))]
  · rfl
  · intro x hx
    have : g x = 0 := by
      by_contra h; exact hx.2 ⟨by linarith [(hs x h).1], by linarith [(hs x h).2]⟩
    simp [this]

theorem mellin_strip_bound {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ x, g x ≠ 0 → a ≤ x ∧ x ≤ b) (σ₀ σ₁ : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → ‖mellin g s‖ ≤ C := by
  set A := a / 2
  set B := b + 1
  have hA : 0 < A := by positivity
  have hAB : A ≤ B := by simp only [A, B]; linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    (f := fun x => ‖g x‖ * (x ^ (σ₀ - 1) + x ^ (σ₁ - 1))) (by
      apply ContinuousOn.mul hg.norm.continuousOn
      apply ContinuousOn.add <;>
      exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1]))
  refine ⟨M * (B - A), fun s h0 h1 => ?_⟩
  rw [mellin_eq_intervalIntegral ha hab hs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B) (C := M)
    (f := fun x => (x : ℂ) ^ (s - 1) * g x) (fun x hx => by
      rw [Set.uIoc_of_le hAB] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (s - 1).re = s.re - 1 := by simp
      rw [hre]
      have hb := hM x ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
      refine le_trans ?_ hb
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rcases le_total 1 x with h | h
      · have := Real.rpow_le_rpow_of_exponent_le h (show s.re - 1 ≤ σ₁ - 1 by linarith)
        linarith [Real.rpow_nonneg hx0.le (σ₀ - 1)]
      · have := Real.rpow_le_rpow_of_exponent_ge hx0 h (show σ₀ - 1 ≤ s.re - 1 by linarith)
        linarith [Real.rpow_nonneg hx0.le (σ₁ - 1)])
  rwa [abs_of_nonneg (by linarith)] at this

theorem mellin_xDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) {s : ℂ} (hs0 : s ≠ 0) :
    mellin (xDeriv f) s = -(s * mellin f s) := by
  have hsupp : Function.support f ⊆ Set.Icc a b := fun x hx => hs x hx
  have hts : tsupport f ⊆ Set.Icc a b := closure_minimal hsupp isClosed_Icc
  have hs' : ∀ x, xDeriv f x ≠ 0 → a ≤ x ∧ x ≤ b := by
    intro x hx
    have : deriv f x ≠ 0 := fun h => hx (by simp [xDeriv, h])
    exact hts (support_deriv_subset this)
  set A := a / 2
  set B := b + 1
  have hA : 0 < A := by positivity
  have hAB : A ≤ B := by simp only [A, B]; linarith
  have hfA : f A = 0 := by by_contra h; have := (hs A h).1; simp only [A] at this; linarith
  have hfB : f B = 0 := by by_contra h; have := (hs B h).2; simp only [B] at this; linarith
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hab' : Set.uIcc A B = Set.Icc A B := Set.uIcc_of_le hAB
  rw [mellin_eq_intervalIntegral ha hab hs', mellin_eq_intervalIntegral ha hab hs]
  have hibp : ∫ x in A..B, f x * (s * (x : ℂ) ^ (s - 1)) =
      f B * (B : ℂ) ^ s - f A * (A : ℂ) ^ s - ∫ x in A..B, deriv f x * (x : ℂ) ^ s := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := f) (u' := deriv f)
      (v := fun x : ℝ => (x : ℂ) ^ s) (v' := fun x : ℝ => s * (x : ℂ) ^ (s - 1)) ?_ ?_ ?_ ?_
    · intro x _
      exact (hf.differentiable one_ne_zero x).hasDerivAt
    · intro x hx
      rw [hab'] at hx
      exact hasDerivAt_ofReal_cpow_const (ne_of_gt (by linarith [hx.1])) hs0
    · exact hdc.intervalIntegrable _ _
    · apply ContinuousOn.intervalIntegrable
      rw [hab']
      intro x hx
      apply ContinuousAt.continuousWithinAt
      exact continuousAt_const.mul (continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1])))
  rw [hfA, hfB] at hibp
  have e1 : ∫ x in A..B, (x : ℂ) ^ (s - 1) * xDeriv f x = ∫ x in A..B, deriv f x * (x : ℂ) ^ s := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [hab'] at hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show 0 < x by linarith [hx.1]).ne'
    simp only [xDeriv]
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]; field_simp
  have e2 : s * ∫ x in A..B, (x : ℂ) ^ (s - 1) * f x = ∫ x in A..B, f x * (s * (x : ℂ) ^ (s - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [e1, e2, hibp]; ring

/-- **Crux leaf V1: Mellin decay in vertical strips.**  For smooth `f` vanishing off
`[a, b] ⊂ (0, ∞)`, `‖s‖^k ‖mellin f s‖` is bounded on every strip `σ₀ ≤ Re s ≤ σ₁`. -/
theorem mellin_strip_decay (k : ℕ) : ∀ {f : ℝ → ℂ}, (∀ j : ℕ, ContDiff ℝ j f) → ∀ {a b : ℝ},
    0 < a → a ≤ b → (∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) → ∀ σ₀ σ₁ : ℝ,
    ∃ C : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → ‖s‖ ^ k * ‖mellin f s‖ ≤ C := by
  induction k with
  | zero =>
    intro f hf a b ha hab hs σ₀ σ₁
    obtain ⟨C, hC⟩ := mellin_strip_bound (hf 0).continuous ha hab hs σ₀ σ₁
    exact ⟨C, fun s h0 h1 => by simpa using hC s h0 h1⟩
  | succ k ih =>
    intro f hf a b ha hab hs σ₀ σ₁
    have hts : tsupport f ⊆ Set.Icc a b := closure_minimal (fun x hx => hs x hx) isClosed_Icc
    have hD : ∀ j : ℕ, ContDiff ℝ j (xDeriv f) := fun j =>
      (Complex.ofRealCLM.contDiff.mul ((hf (j + 1)).deriv' ))
    have hDs : ∀ x, xDeriv f x ≠ 0 → a ≤ x ∧ x ≤ b := by
      intro x hx
      have : deriv f x ≠ 0 := fun h => hx (by simp [xDeriv, h])
      exact hts (support_deriv_subset this)
    obtain ⟨C, hC⟩ := ih hD ha hab hDs σ₀ σ₁
    refine ⟨max C 0, fun s h0 h1 => ?_⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · have := hC s h0 h1
      rw [mellin_xDeriv (by exact_mod_cast hf 1) ha hab hs hs0, norm_neg, norm_mul] at this
      calc ‖s‖ ^ (k + 1) * ‖mellin f s‖ = ‖s‖ ^ k * (‖s‖ * ‖mellin f s‖) := by ring
        _ ≤ C := this
        _ ≤ max C 0 := le_max_left _ _

/-- A compactly supported function with `tsupport ⊆ (0, ∞)` vanishes off some `[a, b]`, `0 < a`. -/
theorem exists_support_Icc {f : ℝ → ℂ} (hc : HasCompactSupport f) (ht : tsupport f ⊆ Set.Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b := by
  rcases (tsupport f).eq_empty_or_nonempty with h | h
  · refine ⟨1, 1, one_pos, le_rfl, fun x hx => ?_⟩
    have := subset_tsupport f hx; rw [h] at this; exact absurd this (Set.notMem_empty x)
  · obtain ⟨a, ha, hamin⟩ := hc.isCompact.exists_isLeast h
    obtain ⟨b, hb⟩ := hc.isCompact.bddAbove
    refine ⟨a, max a b, ht ha, le_max_left _ _, fun x hx => ?_⟩
    have := subset_tsupport f hx
    exact ⟨hamin this, (hb this).trans (le_max_right _ _)⟩
/-- `H(w) = ζ'/ζ(w) + 1/(w − 1)`: the part of `ζ'/ζ` that the VK hypothesis bounds. -/
noncomputable def zetaH (w : ℂ) : ℂ := deriv riemannZeta w / riemannZeta w + 1 / (w - 1)

/-- The smoothed twisted prime sum. -/
noncomputable def smoothTwist (f : ℝ → ℂ) (P t : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) * f (n / P)

/-- The Mellin transform of a continuous function vanishing off `[a, b] ⊂ (0, ∞)` is entire. -/
theorem mellin_differentiable {f : ℝ → ℂ} (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) : Differentiable ℂ (mellin f) := by
  intro s
  have htop : ∀ c : ℝ, f =O[atTop] (· ^ c) := by
    intro c
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop b] with x hx
    have : f x = 0 := by by_contra h; linarith [(hs x h).2]
    simp [this]
  have hbot : ∀ c : ℝ, f =O[nhdsWithin 0 (Set.Ioi 0)] (· ^ c) := by
    intro c
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with x hx
    have : f x = 0 := by by_contra h; linarith [(hs x h).1, show x < a from hx]
    simp [this]
  exact mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hf.locallyIntegrable.locallyIntegrableOn _) (htop _) (by linarith) (hbot _) (by linarith)

/-- `H = ζ'/ζ + 1/(w−1)` is differentiable wherever `w ≠ 1` and `ζ(w) ≠ 0`. -/
theorem zetaH_differentiableAt {w : ℂ} (hw : w ≠ 1) (hz : riemannZeta w ≠ 0) :
    DifferentiableAt ℂ zetaH w := by
  have hd : DifferentiableAt ℂ (deriv riemannZeta) w :=
    ((differentiableOn_riemannZeta.deriv isOpen_compl_singleton) w hw).differentiableAt
      (isOpen_compl_singleton.mem_nhds hw)
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
  unfold zetaH
  exact (hd.div (differentiableAt_riemannZeta hw) hz).add
    ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub_const (1 : ℂ)) hw1)

open LeanFormalizations.Literature in
/-- **VK ⇒ `H` extends holomorphically across `w = 1`.**  The hypothesis at `T = 3` bounds `H` on
a punctured disc around `1`; Riemann's removable-singularity theorem does the rest. -/
theorem zetaH_extends (h : VKZeroFreeLogDeriv) :
    ∃ L : ℂ, ∀ w : ℂ, (w = 1 ∨ riemannZeta w ≠ 0) →
      DifferentiableAt ℂ (Function.update zetaH 1 L) w := by
  obtain ⟨c₀, hc₀, C₀, hVK⟩ := h
  set η := c₀ / (Real.log 3 ^ ((2 : ℝ) / 3) * Real.log (Real.log 3) ^ ((1 : ℝ) / 3))
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  have hη : 0 < η := by
    have : 0 < Real.log (Real.log 3) := Real.log_pos hl3
    positivity
  set r := min η 1
  have hr : 0 < r := lt_min hη one_pos
  -- on the punctured disc, VK at `T = 3` applies
  have hdisc : ∀ w ∈ Metric.ball (1 : ℂ) r, w ≠ 1 →
      riemannZeta w ≠ 0 ∧ ‖zetaH w‖ ≤ C₀ * Real.log 3 := by
    intro w hw hw1
    have hd : ‖w - 1‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have hre : |w.re - 1| < r := by
      have := Complex.abs_re_le_norm (w - 1); simp at this; linarith
    have him : |w.im| < r := by
      have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
    have hreg : InVKRegion c₀ 3 w.re := by
      unfold InVKRegion
      have := (abs_lt.1 hre).1
      have : r ≤ η := min_le_left _ _
      linarith
    have hy : |w.im| ≤ 3 := by linarith [min_le_right η 1]
    have hw' : ((w.re : ℂ) + w.im * I) = w := Complex.re_add_im w
    have := hVK 3 w.re w.im le_rfl hreg hy (by rwa [hw'])
    rw [hw'] at this
    exact ⟨this.1, by simpa [zetaH] using this.2⟩
  set S := Metric.ball (1 : ℂ) r
  have hS : S ∈ nhds (1 : ℂ) := Metric.ball_mem_nhds _ hr
  have hdiffS : DifferentiableOn ℂ zetaH (S \ {1}) := fun w hw =>
    (zetaH_differentiableAt hw.2 (hdisc w hw.1 hw.2).1).differentiableWithinAt
  have hbdd : BddAbove (norm ∘ zetaH '' (S \ {1})) := by
    refine ⟨C₀ * Real.log 3, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hdisc w hw.1 hw.2).2
  refine ⟨limUnder (nhdsWithin 1 {1}ᶜ) zetaH, fun w hw => ?_⟩
  have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove hS hdiffS hbdd
  rcases eq_or_ne w 1 with rfl | hw1
  · exact hrem.differentiableAt hS
  · have hz : riemannZeta w ≠ 0 := hw.resolve_left hw1
    apply (zetaH_differentiableAt hw1 hz).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with v hv
    exact Function.update_of_ne hv _ _

/-- **Contour shift (norm form).**  Cauchy on the rectangle `[σ₁, 2] × [−U, U]`. -/
theorem rect_shift_norm {G : ℂ → ℂ} {σ₁ U : ℝ} (hσ : σ₁ ≤ 2) (hU : 0 ≤ U)
    (hd : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 2 → |s.im| ≤ U → DifferentiableAt ℂ G s) :
    ‖∫ y in (-U)..U, G (2 + y * I)‖ ≤ ‖∫ y in (-U)..U, G (σ₁ + y * I)‖ +
      ‖∫ x in σ₁..2, G (x + U * I)‖ + ‖∫ x in σ₁..2, G (x - U * I)‖ := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    (σ₁ + (-U) * I) (2 + U * I) (by
      intro s hs
      rw [Complex.mem_reProdIm] at hs
      norm_num at hs
      rw [Set.uIcc_of_le hσ, Set.uIcc_of_le (by linarith)] at hs
      exact (hd s hs.1.1 hs.1.2 (abs_le.2 ⟨hs.2.1, hs.2.2⟩)).differentiableWithinAt)
  norm_num at hrect
  simp only [← sub_eq_add_neg] at hrect
  have hI : ∀ z : ℂ, ‖I • z‖ = ‖z‖ := fun z => by rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  set A := ∫ y in (-U)..U, G (2 + y * I)
  set B := ∫ y in (-U)..U, G (σ₁ + y * I)
  set Tp := ∫ x in σ₁..2, G (x + U * I)
  set Bt := ∫ x in σ₁..2, G (x - U * I)
  have hA : I • A = I • B - Bt + Tp := by
    linear_combination hrect
  calc ‖A‖ = ‖I • A‖ := (hI A).symm
    _ = ‖I • B - Bt + Tp‖ := by rw [hA]
    _ ≤ ‖I • B‖ + ‖Bt‖ + ‖Tp‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = ‖B‖ + ‖Tp‖ + ‖Bt‖ := by rw [hI]; ring

/-- **VK width vs the target width.**  For large `T`, with `L = log T`,
`L^{−(2/3+ε)} ≤ c₀/(L^{2/3} (log L)^{1/3}) ≤ 1/2`. -/
theorem vk_width_eventually {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (Real.log T ^ ((2 : ℝ) / 3 + ε))⁻¹ ≤
        c₀ / (Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)) ∧
      c₀ / (Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)) ≤ 1 / 2 := by
  have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ c₀ ^ 3 * L ^ (3 * ε) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by positivity : 0 < 3 * ε)).bound
      (by positivity : 0 < c₀ ^ 3), eventually_ge_atTop (0:ℝ)] with L hL hL0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _)] at hL
    exact (le_abs_self _).trans hL
  have h2 : ∀ᶠ L : ℝ in atTop, 2 * c₀ ≤ L ^ ((2 : ℝ) / 3) :=
    (tendsto_rpow_atTop (by norm_num)).eventually (eventually_ge_atTop _)
  have h3 : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.log L :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [Real.tendsto_log_atTop.eventually (h1.and (h2.and (h3.and (eventually_gt_atTop 0))))]
    with T ⟨ha, hb, hc, hL0⟩
  set L := Real.log T
  have hl0 : 0 ≤ Real.log L := by linarith
  have hcube : Real.log L ^ ((1 : ℝ) / 3) ≤ c₀ * L ^ ε := by
    calc Real.log L ^ ((1 : ℝ) / 3) ≤ (c₀ ^ 3 * L ^ (3 * ε)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hl0 ha (by norm_num)
      _ = c₀ * L ^ ε := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hc₀.le, ← Real.rpow_mul hL0.le]
          rw [show (3 * ε) * (1 / 3) = ε by ring]; norm_num
  have hA : 0 < L ^ ((2 : ℝ) / 3) := by positivity
  have hB : 1 ≤ Real.log L ^ ((1 : ℝ) / 3) := Real.one_le_rpow hc (by norm_num)
  have hden : 0 < L ^ ((2 : ℝ) / 3) * Real.log L ^ ((1 : ℝ) / 3) := by positivity
  constructor
  · rw [le_div_iff₀ hden, inv_mul_eq_div, div_le_iff₀ (by positivity),
      show L ^ ((2 : ℝ) / 3 + ε) = L ^ ((2 : ℝ) / 3) * L ^ ε from Real.rpow_add hL0 _ _]
    calc L ^ ((2 : ℝ) / 3) * Real.log L ^ ((1 : ℝ) / 3) ≤ L ^ ((2 : ℝ) / 3) * (c₀ * L ^ ε) :=
          mul_le_mul_of_nonneg_left hcube hA.le
      _ = c₀ * (L ^ ((2 : ℝ) / 3) * L ^ ε) := by ring
  · rw [div_le_iff₀ hden]
    nlinarith

/-- `H` is bounded on the line `Re w = 2`. -/
theorem zetaH_bound_two : ∃ B : ℝ, ∀ w : ℂ, w.re = 2 → ‖zetaH w‖ ≤ B := by
  have hs2 : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  set B0 := ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖
  refine ⟨B0 + 1, fun w hw => ?_⟩
  have hw1 : 1 < w.re := by rw [hw]; norm_num
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw1
  have hterm : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w n‖ =
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ := by
    intro n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hw]; norm_num
  have hsum : Summable fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ :=
    summable_norm_iff.mpr hs2
  have hLb : ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w‖ ≤ B0 := by
    rw [LSeries]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr hterm))
    exact hsum.congr fun n => (hterm n).symm
  have hinv : ‖1 / (w - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_one (norm_pos_iff.2 (fun h => by
      have := congrArg Complex.re h; simp at this; linarith))]
    have := Complex.abs_re_le_norm (w - 1)
    simp only [sub_re, one_re, hw] at this; norm_num at this; linarith
  unfold zetaH
  have : deriv riemannZeta w / riemannZeta w =
      -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w := by
    rw [hL]; ring
  rw [this]
  calc ‖-LSeries _ w + 1 / (w - 1)‖ ≤ ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w‖ +
        ‖1 / (w - 1)‖ := by rw [← norm_neg (LSeries _ w)]; exact norm_add_le _ _
    _ ≤ B0 + 1 := add_le_add hLb hinv

/-- Pointwise Mellin bounds on the strip `1/2 ≤ Re s ≤ 2`: `‖F s‖ ≤ K/(1 + y²)` and
`‖F s‖ y⁴ ≤ K`, `y = Im s`. -/
theorem mellin_pointwise {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖mellin f s‖ ≤ K * (1 + s.im ^ 2)⁻¹ ∧ ‖mellin f s‖ * s.im ^ 4 ≤ K := by
  obtain ⟨K0, h0⟩ := mellin_strip_decay 0 hf ha hab hs (1/2) 2
  obtain ⟨K2, h2⟩ := mellin_strip_decay 2 hf ha hab hs (1/2) 2
  obtain ⟨K4, h4⟩ := mellin_strip_decay 4 hf ha hab hs (1/2) 2
  refine ⟨|K0| + |K2| + |K4|, by positivity, fun s hs0 hs1 => ⟨?_, ?_⟩⟩
  · have e0 := h0 s hs0 hs1
    have e2 := h2 s hs0 hs1
    simp only [pow_zero, one_mul] at e0
    have hy : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
      have := Complex.abs_im_le_norm s
      nlinarith [abs_nonneg s.im, sq_abs s.im]
    rw [le_mul_inv_iff₀ (by positivity)]
    have hF := norm_nonneg (mellin f s)
    nlinarith [le_abs_self K0, le_abs_self K2, abs_nonneg K4, mul_le_mul_of_nonneg_right hy hF]
  · have e4 := h4 s hs0 hs1
    have hy : s.im ^ 4 ≤ ‖s‖ ^ 4 := by
      have := Complex.abs_im_le_norm s
      have h2 : s.im ^ 4 = |s.im| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ s.im).symm
      rw [h2]; exact pow_le_pow_left₀ (abs_nonneg _) this 4
    have hF := norm_nonneg (mellin f s)
    nlinarith [le_abs_self K4, abs_nonneg K0, abs_nonneg K2, mul_le_mul_of_nonneg_left hy hF]

/-- `y ↦ mellin f (2 + iy)` is continuous, integrable, and `≤ K/(1+y²)`. -/
theorem mellin_vertical_facts {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ y : ℝ, ‖mellin f (2 + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹) ∧
      Continuous (fun y : ℝ => mellin f (2 + y * I)) ∧
      Integrable (fun y : ℝ => mellin f (2 + y * I)) := by
  obtain ⟨K, hK0, hK⟩ := mellin_pointwise hf ha hab hs
  have hb : ∀ y : ℝ, ‖mellin f (2 + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
    intro y
    have := (hK (2 + y * I) (by simp; norm_num) (by simp)).1
    simpa using this
  have hc : Continuous (fun y : ℝ => mellin f (2 + y * I)) :=
    (mellin_differentiable (hf 0).continuous ha hs).continuous.comp (by fun_prop)
  exact ⟨K, hK0, hb, hc, (integrable_inv_one_add_sq.const_mul K).mono' hc.aestronglyMeasurable
    (Eventually.of_forall hb)⟩

/-- **Mellin inversion on `Re s = 2`.** -/
theorem mellin_inversion_two {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) {x : ℝ} (hx : 0 < x) :
    f x = ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, (x : ℂ) ^ (-(2 + y * I)) * mellin f (2 + y * I) := by
  obtain ⟨K, -, -, -, hint⟩ := mellin_vertical_facts hf ha hab hs
  have hconv : MellinConvergent f (2 : ℝ) := by
    unfold MellinConvergent
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (((2 : ℝ) : ℂ) - 1) • f t) (Set.Icc a b) := by
      intro u hu
      apply ContinuousAt.continuousWithinAt
      exact (continuousAt_ofReal_cpow_const u _ (Or.inr (by linarith [hu.1]))).smul
        (hf 0).continuous.continuousAt
    refine (hcont.integrableOn_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi fun u hu => ?_
    have : f u = 0 := by by_contra h; exact hu.2 (hs u h)
    simp [this]
  have hvert : VerticalIntegrable (mellin f) (2 : ℝ) := by
    unfold VerticalIntegrable; push_cast; exact hint
  have := mellinInv_mellin_eq (2 : ℝ) f hx hconv hvert (hf 0).continuous.continuousAt
  rw [← this, mellinInv]
  push_cast
  simp only [smul_eq_mul]
  rw [Complex.real_smul]; push_cast; ring

/-- **V4, main-term half.**  If `f(x/P) = 0` for `x < 1`, then
`F(1 − it) P^{1−it} = (1/2π) ∫ F(2+iy) P^{2+iy} / (2+iy+it−1) dy`. -/
theorem mainTerm_eq_vertical {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) {P : ℝ} (hP : 1 ≤ a * P) (t : ℝ) :
    mellin f (1 - t * I) * (P : ℂ) ^ (1 - t * I) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) /
        (2 + y * I + t * I - 1) := by
  obtain ⟨K, hK0, hKb, hKc, hKi⟩ := mellin_vertical_facts hf ha hab hs
  have hP0 : 0 < P := by
    by_contra h; push Not at h; nlinarith
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  set c : ℂ := ((1 / (2 * π) : ℝ) : ℂ)
  set s : ℝ → ℂ := fun y => 2 + y * I with hs_def
  set Φ : ℝ → ℝ → ℂ := fun x y => (x : ℂ) ^ (-(s y + t * I)) * (mellin f (s y) * (P : ℂ) ^ (s y))
    with hΦ
  -- Claim 1: inversion inside the `x`-integral
  have hc1 : ∀ x : ℝ, 0 < x → (x : ℂ) ^ (-(t * I)) * f (x / P) = c * ∫ y, Φ x y := by
    intro x hx
    rw [mellin_inversion_two hf ha hab hs (div_pos hx hP0), ← mul_assoc, mul_comm _ c, mul_assoc,
      ← integral_const_mul]
    refine congrArg (c * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp only [hΦ, hs_def]
    rw [show ((x / P : ℝ) : ℂ) = (x : ℂ) * ((P⁻¹ : ℝ) : ℂ) by push_cast; ring,
      mul_cpow_ofReal_nonneg hx.le (inv_nonneg.2 hP0.le), Complex.ofReal_inv,
      inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hP0.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg (P : ℂ), inv_inv,
      show -((2 : ℂ) + y * I + t * I) = -(2 + y * I) + -(t * I) by ring,
      Complex.cpow_add _ _ hx0]
    ring
  -- Claim 2: the inner `x`-integral
  have hc2 : ∀ y : ℝ, ∫ x in Set.Ioi (1 : ℝ), Φ x y =
      mellin f (s y) * (P : ℂ) ^ (s y) / (s y + t * I - 1) := by
    intro y
    simp only [hΦ]
    rw [integral_mul_const, integral_Ioi_cpow_of_lt (by simp [hs_def]) one_pos]
    have hne : -(s y + t * I) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [hs_def] at this; norm_num at this
    have hne' : s y + t * I - 1 ≠ 0 := by
      intro h; apply hne; linear_combination -h
    rw [Complex.ofReal_one, Complex.one_cpow]
    field_simp
    ring
  -- Claim 3: Fubini
  have hint : Integrable (Function.uncurry Φ) ((volume.restrict (Set.Ioi (1 : ℝ))).prod volume) := by
    have hbound : Integrable (fun z : ℝ × ℝ => z.1 ^ (-2 : ℝ) * (K * P ^ 2 * (1 + z.2 ^ 2)⁻¹))
        ((volume.restrict (Set.Ioi (1 : ℝ))).prod volume) :=
      Integrable.mul_prod (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
        (integrable_inv_one_add_sq.const_mul _)
    have hm : Measurable fun y : ℝ => mellin f (2 + y * I) := hKc.measurable
    have hmeas : Measurable (Function.uncurry Φ) := by
      show Measurable fun z : ℝ × ℝ => (z.1 : ℂ) ^ (-(2 + (z.2 : ℂ) * I + t * I)) *
        (mellin f (2 + z.2 * I) * (P : ℂ) ^ (2 + (z.2 : ℂ) * I))
      refine Measurable.mul (Measurable.pow (measurable_ofReal.comp measurable_fst) ?_)
        ((hm.comp measurable_snd).mul (Measurable.pow measurable_const ?_)) <;> fun_prop
    refine hbound.mono' hmeas.aestronglyMeasurable ?_
    · rw [Measure.ae_prod_iff_ae_ae]
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
        refine Eventually.of_forall fun y => ?_
        have hx0 : 0 < x := by linarith [show (1:ℝ) < x from hx]
        simp only [Function.uncurry, hΦ, hs_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.norm_cpow_eq_rpow_re_of_pos hP0]
        have hre1 : (-((2:ℂ) + y * I + t * I)).re = -2 := by simp
        have hre2 : ((2:ℂ) + y * I).re = 2 := by simp
        rw [hre1, hre2, show P ^ (2:ℝ) = P ^ 2 by norm_cast]
        have := hKb y
        have h0 : 0 ≤ x ^ (-2:ℝ) := Real.rpow_nonneg hx0.le _
        calc x ^ (-2:ℝ) * (‖mellin f (2 + y * I)‖ * P ^ 2)
            ≤ x ^ (-2:ℝ) * (K * (1 + y ^ 2)⁻¹ * P ^ 2) := by gcongr
          _ = _ := by ring
      · exact measurableSet_le hmeas.norm (by fun_prop)
  -- Claim 4: the left side as an `x`-integral over `(1, ∞)`
  have hPinv : ((P⁻¹ : ℝ) : ℂ) ^ (-(1 - t * I)) = (P : ℂ) ^ (1 - t * I) := by
    rw [Complex.ofReal_inv, inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hP0.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg, inv_inv]
  have hL : mellin f (1 - t * I) * (P : ℂ) ^ (1 - t * I) =
      ∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (-(t * I)) * f (x / P) := by
    have h1 := mellin_comp_mul_left f (1 - t * I) (inv_pos.2 hP0)
    rw [hPinv, smul_eq_mul] at h1
    rw [mul_comm, ← h1, mellin]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun x (hx : x ∈ Set.Ioi (1:ℝ)) => Set.mem_Ioi.mpr (show (0:ℝ) < x by linarith [Set.mem_Ioi.mp hx]))]
    · refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [smul_eq_mul]
      rw [show 1 - (t : ℂ) * I - 1 = -(t * I) by ring, div_eq_inv_mul]
    · have : ∀ᵐ x : ℝ, x ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [this] with x hx1 hx
      have hx' : x < 1 := lt_of_le_of_ne (not_lt.1 hx.2) hx1
      have : f (P⁻¹ * x) = 0 := by
        by_contra h
        have := (hs _ h).1
        have : a * P ≤ x := by
          calc a * P ≤ P⁻¹ * x * P := mul_le_mul_of_nonneg_right this hP0.le
            _ = x := by field_simp
        linarith
      simp [this]
  rw [hL, setIntegral_congr_fun measurableSet_Ioi (fun x hx => hc1 x (by
      linarith [show (1:ℝ) < x from hx])), integral_const_mul, integral_integral_swap hint]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hc2)

/-- Mellin inversion at `x/P`, twisted by `x^{−it}`. -/
theorem twist_inversion {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) {P : ℝ} (hP0 : 0 < P) (t : ℝ) {x : ℝ}
    (hx : 0 < x) :
    (x : ℂ) ^ (-(t * I)) * f (x / P) = ((1 / (2 * π) : ℝ) : ℂ) *
      ∫ y : ℝ, (x : ℂ) ^ (-(2 + y * I + t * I)) * (mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I)) := by
  rw [mellin_inversion_two hf ha hab hs (div_pos hx hP0), ← mul_assoc,
    mul_comm _ ((1 / (2 * π) : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
  refine congrArg (((1 / (2 * π) : ℝ) : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  beta_reduce
  rw [show ((x / P : ℝ) : ℂ) = (x : ℂ) * ((P⁻¹ : ℝ) : ℂ) by push_cast; ring,
    mul_cpow_ofReal_nonneg hx.le (inv_nonneg.2 hP0.le), Complex.ofReal_inv,
    inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hP0.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg (P : ℂ), inv_inv,
    show -((2 : ℂ) + y * I + t * I) = -(2 + y * I) + -(t * I) by ring,
    Complex.cpow_add _ _ hx0]
  ring

/-- **V4, prime-sum half.** `S = (1/2π) ∫ F(2+iy) P^{2+iy} L(Λ, 2+iy+it) dy`. -/
theorem smoothTwist_eq_vertical {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) {P : ℝ} (hP0 : 0 < P) (t : ℝ) :
    smoothTwist f P t = ((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, mellin f (2 + y * I) *
      (P : ℂ) ^ (2 + y * I) * LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        (2 + y * I + t * I) := by
  obtain ⟨K, hK0, hKb, hKc, hKi⟩ := mellin_vertical_facts hf ha hab hs
  set c : ℂ := ((1 / (2 * π) : ℝ) : ℂ)
  set Λc : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) with hΛc
  set h : ℝ → ℂ := fun y => mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) with hh
  set G : ℕ → ℝ → ℂ := fun n y => LSeries.term Λc (2 + y * I + t * I) n * h y with hG
  set an : ℕ → ℝ := fun n => ‖LSeries.term Λc 2 n‖ with han
  have hsum : Summable an :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  have hterm : ∀ (n : ℕ) (y : ℝ), ‖LSeries.term Λc (2 + y * I + t * I) n‖ = an n := by
    intro n y; simp only [han]; rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
  have hhn : ∀ y, ‖h y‖ = ‖mellin f (2 + y * I)‖ * P ^ 2 := by
    intro y
    simp only [hh, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hP0]
    simp
  have hhc : Continuous h := by
    refine hKc.mul (continuous_iff_continuousAt.2 fun y => ?_)
    exact (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt.const_cpow
      (Or.inl (by exact_mod_cast hP0.ne'))
  have hhi : Integrable h := by
    refine (hKi.norm.mul_const (P ^ 2)).mono' hhc.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [hhn]
  have hGm : ∀ n, Continuous (fun y : ℝ => LSeries.term Λc (2 + y * I + t * I) n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn]
      refine continuous_const.div ?_ fun y => ?_
      · exact continuous_iff_continuousAt.2 fun y =>
          (by fun_prop : Continuous fun y : ℝ => 2 + (y : ℂ) * I + t * I).continuousAt.const_cpow
            (Or.inl (by exact_mod_cast hn))
      · exact Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
          intro h0; have := congrArg Complex.re h0; simp at this) |>.2 (by exact_mod_cast hn)
  have hGi : ∀ n, Integrable (G n) := by
    intro n
    refine (hhi.norm.const_mul (an n)).mono' ((hGm n).mul hhc).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [hG, norm_mul, hterm]; rfl
  have hGn : ∀ n, ∫ y, ‖G n y‖ = an n * ∫ y, ‖h y‖ := by
    intro n
    rw [← integral_const_mul]
    congr 1; ext y; simp only [hG, norm_mul, hterm]
  have hGs : Summable fun n => ∫ y, ‖G n y‖ := by
    simp only [hGn]; exact hsum.mul_right _
  -- per-`n` inversion
  have hper : ∀ n : ℕ, Λc n * (n : ℂ) ^ (-((t : ℂ) * I)) * f (n / P) = c * ∫ y, G n y := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hΛc, hG]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have := twist_inversion hf ha hab hs hP0 t hn0
    rw [Complex.ofReal_natCast] at this
    rw [mul_assoc, this, mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hG, LSeries.term_of_ne_zero hn, hh]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    ring
  have hL : ∀ y : ℝ, ∑' n, G n y = h y * LSeries Λc (2 + y * I + t * I) := by
    intro y
    simp only [hG, LSeries]
    rw [tsum_mul_right, mul_comm]
  unfold smoothTwist
  rw [tsum_congr hper, tsum_mul_left, integral_tsum_of_summable_integral_norm hGi hGs]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hL)

/-- **Crux leaf V4 (Perron at `Re s = 2`, main term subtracted).**  Once `f(x/P)` vanishes for
`x ≤ 1` (`a P ≥ 1`): `S − F(1 − it) P^{1−it} = −(1/2π) ∫ F(2+iy) P^{2+iy} H(2+iy+it) dy`.
English proof: Mellin inversion `mellinInv_mellin_eq` at `x = n/P`, Fubini against
`∑ Λ(n) n^{-2}` (absolutely convergent, `mellin_strip_decay` k = 2 for integrability),
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`; the main term is `∫_1^∞ x^{−it} f(x/P) dx`
(`mellin_comp_mul_left`) whose Mellin–Perron form is `∫ F(s) P^s/(s + it − 1)` since
`∫_1^∞ x^{−s−it} dx = 1/(s+it−1)`.  Confidence 95%. -/
theorem smoothTwist_sub_main_eq {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) {P : ℝ} (hP : 1 ≤ a * P) (t : ℝ) :
    smoothTwist f P t - mellin f (1 - t * I) * (P : ℂ) ^ (1 - t * I) =
      -((1 / (2 * π) : ℝ) : ℂ) * ∫ y : ℝ, mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) *
        zetaH (2 + y * I + t * I) := by
  have hP0 : 0 < P := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨K, hK0, hKb, hKc, hKi⟩ := mellin_vertical_facts hf ha hab hs
  obtain ⟨B, hB⟩ := zetaH_bound_two
  have hhn : ∀ y : ℝ, ‖mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I)‖ =
      ‖mellin f (2 + y * I)‖ * P ^ 2 := by
    intro y
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hP0]
    simp
  have hhc : Continuous fun y : ℝ => mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) := by
    refine hKc.mul (continuous_iff_continuousAt.2 fun y => ?_)
    exact (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt.const_cpow
      (Or.inl (by exact_mod_cast hP0.ne'))
  have hhi : Integrable fun y : ℝ => mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) := by
    refine (hKi.norm.mul_const (P ^ 2)).mono' hhc.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [hhn]
  have hw1 : ∀ y : ℝ, 1 < (2 + (y : ℂ) * I + t * I).re := fun y => by simp
  have hwne : ∀ y : ℝ, (2 + (y : ℂ) * I + t * I) - 1 ≠ 0 := fun y h0 => by
    have := congrArg Complex.re h0; simp at this; norm_num at this
  have hzc : Continuous fun y : ℝ => zetaH (2 + y * I + t * I) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hw : (2 + (y : ℂ) * I + t * I) ≠ 1 := fun h0 => hwne y (by rw [h0]; ring)
    have hz : riemannZeta (2 + (y : ℂ) * I + t * I) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (hw1 y)
    exact (zetaH_differentiableAt hw hz).continuousAt.comp
      (f := fun y : ℝ => 2 + (y : ℂ) * I + t * I) (by fun_prop)
  have hzi : Integrable fun y : ℝ => mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) *
      zetaH (2 + y * I + t * I) := by
    refine (hhi.norm.mul_const |B|).mono' (hhc.mul hzc).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hB _ (by simp)).trans (le_abs_self B)) (norm_nonneg _)
  have hdi : Integrable fun y : ℝ => mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) /
      (2 + y * I + t * I - 1) := by
    refine hhi.norm.mono' (hhc.div (by fun_prop) hwne).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    · rw [norm_div]
      refine div_le_self (norm_nonneg _) ?_
      have := Complex.abs_re_le_norm (2 + (y : ℂ) * I + t * I - 1)
      have hre : (2 + (y : ℂ) * I + t * I - 1).re = 1 := by simp; norm_num
      rw [hre] at this; simpa using this
  have hpt : ∀ y : ℝ, mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 + y * I + t * I) =
      mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) / (2 + y * I + t * I - 1) -
        mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) * zetaH (2 + y * I + t * I) := by
    intro y
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hw1 y), zetaH]
    field_simp [hwne y]
    ring
  rw [smoothTwist_eq_vertical hf ha hab hs hP0 t, mainTerm_eq_vertical hf ha hab hs hP t,
    integral_congr_ae (Eventually.of_forall hpt), integral_sub hdi hzi]
  ring

set_option maxHeartbeats 4000000 in
/-- **Crux leaf V5 (contour shift + estimates).**  Under VK, the vertical integral of V4 is
`≪ P exp(−log P/(log T)^{2/3+ε}) log T + 1`.  English proof: `H(· + it)` is holomorphic on
`[σ₁, 2] × [−T/2, T/2]`, `σ₁ = 1 − c₀/((log T)^{2/3}(log log T)^{1/3})` (VK: no zeros, the
singularity at `w = 1` is removable since `H` is bounded there); shift the segment
`|y| ≤ T/2` to `Re s = σ₁` (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`); the
left side is `≪ P^{σ₁} log T ∫|F|`, the horizontal sides and the tails `|y| > T/2` on `Re s = 2`
are `≪ P² T^{−2} log T ≤ log T`... using `mellin_strip_decay` with `k = 3`; finally
`c₀/((log T)^{2/3}(log log T)^{1/3}) ≥ (log T)^{−2/3−ε}` for large `T` (bounded `T` absorbed in
`C`).  Confidence 90%. -/
theorem vertical_integral_bound (h : VKZeroFreeLogDeriv) {f : ℝ → ℂ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ P T t : ℝ, 2 ≤ P → 3 ≤ T → P ≤ T → |t| ≤ T / 2 →
      ‖∫ y : ℝ, mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) * zetaH (2 + y * I + t * I)‖ ≤
        C * (P * Real.exp (-(Real.log P / Real.log T ^ ((2 : ℝ) / 3 + ε))) * Real.log T + 1) := by
  obtain ⟨L0, hL0⟩ := zetaH_extends h
  obtain ⟨c₀, hc₀, C₀, hVK⟩ := h
  obtain ⟨B, hB⟩ := zetaH_bound_two
  obtain ⟨K, hK0, hK⟩ := mellin_pointwise hf ha hab hs
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 ((vk_width_eventually hc₀ hε).and
    (eventually_ge_atTop (3:ℝ)))
  have hFd : Differentiable ℂ (mellin f) := mellin_differentiable (hf 0).continuous ha hs
  set Ctriv := T₁ ^ 2 * |B| * K * π
  set Cbig := K * π * |C₀| + 64 * K * |C₀| + 8 * K * π * |B|
  have hCtriv : 0 ≤ Ctriv := by positivity
  have hCbig : 0 ≤ Cbig := by positivity
  refine ⟨Ctriv + Cbig, fun P T t hP hT hPT ht => ?_⟩
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  set L := Real.log T with hLdef
  have hL1 : 1 ≤ L := by
    have : (1:ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
    linarith [Real.log_le_log (by norm_num) hT]
  have hLpos : 0 < L := by linarith
  set Lp := L ^ ((2 : ℝ) / 3 + ε) with hLp
  have hLp1 : 1 ≤ Lp := Real.one_le_rpow hL1 (by positivity)
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  set e := Real.exp (-(Real.log P / Lp)) with he
  have hPe : 1 ≤ P * e := by
    have : P * e = Real.exp (Real.log P - Real.log P / Lp) := by
      rw [he, sub_eq_add_neg, Real.exp_add, Real.exp_log hP0]
    rw [this]; apply Real.one_le_exp
    have : Real.log P / Lp ≤ Real.log P := div_le_self hlogP hLp1
    linarith
  set E := P * e * L + 1 with hE
  have hE1 : 1 ≤ E := by have : 0 ≤ P * e * L := by positivity
                         linarith
  have hLE : L ≤ P * e * L := by nlinarith
  -- the integrand on `Re s = 2`
  set g : ℝ → ℂ := fun y => mellin f (2 + y * I) * (P : ℂ) ^ (2 + y * I) *
    zetaH (2 + y * I + t * I) with hg
  have hcpow : ∀ s : ℂ, ‖(P : ℂ) ^ s‖ = P ^ s.re := fun s =>
    Complex.norm_cpow_eq_rpow_re_of_pos hP0 s
  have hgb : ∀ y : ℝ, ‖g y‖ ≤ K * P ^ 2 * |B| * (1 + y ^ 2)⁻¹ := by
    intro y
    have h1 := (hK (2 + y * I) (by simp; norm_num) (by simp)).1
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
      zero_add, Complex.re_ofNat, Complex.im_ofNat] at h1
    have h2 := hB (2 + y * I + t * I) (by simp)
    simp only [hg, norm_mul, hcpow]
    have hre : (2 + (y : ℂ) * I).re = 2 := by simp
    have him : (2 + (y : ℂ) * I).im = y := by simp
    rw [hre, him] at *
    rw [show P ^ (2:ℝ) = P ^ 2 by norm_cast] 
    have : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
    calc ‖mellin f (2 + y * I)‖ * P ^ 2 * ‖zetaH (2 + y * I + t * I)‖
        ≤ (K * (1 + y ^ 2)⁻¹) * P ^ 2 * |B| :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) (h2.trans (le_abs_self B))
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hgc : Continuous g := by
    apply Continuous.mul
    · apply Continuous.mul
      · exact hFd.continuous.comp (by fun_prop)
      · exact continuous_iff_continuousAt.2 fun y =>
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt.const_cpow
            (Or.inl (by exact_mod_cast hP0.ne'))
    · refine continuous_iff_continuousAt.2 fun y => ?_
      have hw : (2 + (y : ℂ) * I + t * I) ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this
      have hz : riemannZeta (2 + (y : ℂ) * I + t * I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by simp)
      exact (zetaH_differentiableAt hw hz).continuousAt.comp (f := fun y : ℝ => 2 + (y : ℂ) * I + t * I)
        (by fun_prop)
  have hgi : Integrable g :=
    (integrable_inv_one_add_sq.const_mul (K * P ^ 2 * |B|)).mono' hgc.aestronglyMeasurable
      (Eventually.of_forall hgb)
  have htriv : ‖∫ y, g y‖ ≤ K * P ^ 2 * |B| * π := by
    calc ‖∫ y, g y‖ ≤ ∫ y, K * P ^ 2 * |B| * (1 + y ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall hgb)
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  change ‖∫ y, g y‖ ≤ (Ctriv + Cbig) * E
  rcases lt_or_ge T T₁ with hTT | hTT
  · -- bounded `T`
    calc ‖∫ y, g y‖ ≤ K * P ^ 2 * |B| * π := htriv
      _ ≤ Ctriv := by
          have : P ^ 2 ≤ T₁ ^ 2 := pow_le_pow_left₀ hP0.le (by linarith) 2
          simp only [Ctriv]
          have hKB : 0 ≤ K * |B| * π := by positivity
          nlinarith
      _ ≤ (Ctriv + Cbig) * E := by nlinarith
  · obtain ⟨⟨hη1, hη2⟩, -⟩ := hT₁ T hTT
    set η := c₀ / (Real.log T ^ ((2 : ℝ) / 3) * Real.log (Real.log T) ^ ((1 : ℝ) / 3)) with hη
    have hη0 : 0 < η := lt_of_lt_of_le (inv_pos.2 (by positivity)) hη1
    set σ₁ := 1 - η with hσ₁
    set U := T / 2 with hU
    have hU1 : 1 ≤ U := by rw [hU]; linarith
    have hT0 : 0 < T := by linarith
    -- VK in usable form
    have hreg : ∀ w : ℂ, σ₁ ≤ w.re → |w.im| ≤ T → w ≠ 1 →
        riemannZeta w ≠ 0 ∧ ‖zetaH w‖ ≤ |C₀| * L := by
      intro w hw him hw1
      have hw' : ((w.re : ℂ) + w.im * I) = w := Complex.re_add_im w
      have := hVK T w.re w.im hT (by unfold InVKRegion; rw [← hη]; linarith) him (by rwa [hw'])
      rw [hw'] at this
      refine ⟨this.1, ?_⟩
      have h2 := this.2
      simp only [zetaH]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hLpos.le)
    set Hh := Function.update zetaH 1 L0 with hHh
    set G : ℂ → ℂ := fun s => mellin f s * (P : ℂ) ^ s * Hh (s + t * I) with hG
    have hGd : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 2 → |s.im| ≤ U → DifferentiableAt ℂ G s := by
      intro s h1 h2 h3
      have hw : s + t * I = 1 ∨ riemannZeta (s + t * I) ≠ 0 := by
        by_cases h : s + t * I = 1
        · exact Or.inl h
        · refine Or.inr (hreg _ (by simpa using h1) ?_ h).1
          simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
          calc |s.im + t| ≤ |s.im| + |t| := abs_add_le _ _
            _ ≤ T := by linarith
      exact ((hFd s).mul ((differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast hP0.ne')))).mul
        ((hL0 _ hw).comp s (differentiableAt_id.add_const _))
    have hshift := rect_shift_norm (G := G) (σ₁ := σ₁) (U := U) (by linarith) (by linarith) hGd
    have hGg : ∫ y in (-U)..U, G (2 + y * I) = ∫ y in (-U)..U, g y := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hw : (2 + (y : ℂ) * I + t * I) ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this
      simp only [hG, hg, hHh, Function.update_of_ne hw]
    rw [hGg] at hshift
    -- (1) tails
    have hsplit : ∫ y, g y = (∫ y in (-U)..U, g y) + ∫ y in (Set.Ioc (-U) U)ᶜ, g y := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_add_compl measurableSet_Ioc hgi]
    set c2 := 2 * K * P ^ 2 * |B| / U ^ 2 with hc2
    have htailpt : ∀ y ∈ (Set.Ioc (-U) U)ᶜ, ‖g y‖ ≤ c2 * (1 + y ^ 2)⁻¹ := by
      intro y hy
      have hyU : U ≤ |y| := by
        simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with hy | hy
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hy1 : 1 ≤ y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      have hyU2 : U ^ 2 ≤ y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
      have h1 := (hK (2 + y * I) (by simp; norm_num) (by simp)).2
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        zero_add, Complex.im_ofNat] at h1
      have h2 := hB (2 + y * I + t * I) (by simp)
      have hF : ‖mellin f (2 + y * I)‖ ≤ 2 * K / U ^ 2 * (1 + y ^ 2)⁻¹ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (U ^ 2),
          ← mul_assoc, le_mul_inv_iff₀ (by positivity)]
        have hFn := norm_nonneg (mellin f (2 + y * I))
        have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
        nlinarith [mul_le_mul_of_nonneg_left hyU2 hFn, mul_le_mul_of_nonneg_left hy1 hFn]
      simp only [hg, norm_mul, hcpow]
      have hre : (2 + (y : ℂ) * I).re = 2 := by simp
      rw [hre, show P ^ (2:ℝ) = P ^ 2 by norm_cast]
      calc ‖mellin f (2 + y * I)‖ * P ^ 2 * ‖zetaH (2 + y * I + t * I)‖
          ≤ (2 * K / U ^ 2 * (1 + y ^ 2)⁻¹) * P ^ 2 * |B| :=
            mul_le_mul (mul_le_mul_of_nonneg_right hF (by positivity)) (h2.trans (le_abs_self B))
              (norm_nonneg _) (by positivity)
        _ = c2 * (1 + y ^ 2)⁻¹ := by rw [hc2]; ring
    have htail : ‖∫ y in (Set.Ioc (-U) U)ᶜ, g y‖ ≤ 8 * K * π * |B| := by
      calc ‖∫ y in (Set.Ioc (-U) U)ᶜ, g y‖ ≤ ∫ y in (Set.Ioc (-U) U)ᶜ, c2 * (1 + y ^ 2)⁻¹ :=
            norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _).integrableOn
              ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall htailpt))
        _ ≤ ∫ y, c2 * (1 + y ^ 2)⁻¹ :=
            setIntegral_le_integral (integrable_inv_one_add_sq.const_mul _)
              (Eventually.of_forall fun y => by positivity)
        _ = c2 * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
        _ ≤ 8 * K * π * |B| := by
            rw [hc2, hU]
            have : P ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hP0.le hPT 2
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            have hKB : 0 ≤ K * |B| * π := by positivity
            nlinarith
    have hσ₁lo : 1 / 2 ≤ σ₁ := by rw [hσ₁]; linarith
    have hσ₁hi : σ₁ < 1 := by rw [hσ₁]; linarith
    have hPσ : P ^ σ₁ ≤ P * e := by
      have e1 : P * e = Real.exp (Real.log P - Real.log P / Lp) := by
        rw [he, sub_eq_add_neg, Real.exp_add, Real.exp_log hP0]
      rw [e1, Real.rpow_def_of_pos hP0]
      apply Real.exp_le_exp.2
      have : Real.log P / Lp ≤ Real.log P * η := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hη1 hlogP
      rw [hσ₁]; nlinarith
    -- (2) the left side
    have hleftpt : ∀ y : ℝ, |y| ≤ U → ‖G (σ₁ + y * I)‖ ≤ (K * (P * e) * (|C₀| * L)) * (1 + y ^ 2)⁻¹ := by
      intro y hy
      have h1 := (hK (σ₁ + y * I) (by simpa using hσ₁lo) (by simp; linarith)).1
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        zero_add] at h1
      have hw1 : σ₁ + (y : ℂ) * I + t * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have h3 := (hreg (σ₁ + y * I + t * I) (by simp) (by
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
          zero_add]
        calc |y + t| ≤ |y| + |t| := abs_add_le _ _
          _ ≤ T := by linarith) hw1).2
      simp only [hG, hHh, Function.update_of_ne hw1, norm_mul, hcpow]
      have hre : (σ₁ + (y : ℂ) * I).re = σ₁ := by simp
      rw [hre]
      calc ‖mellin f (σ₁ + y * I)‖ * P ^ σ₁ * ‖zetaH (σ₁ + y * I + t * I)‖
          ≤ (K * (1 + y ^ 2)⁻¹) * (P * e) * (|C₀| * L) :=
            mul_le_mul (mul_le_mul h1 hPσ (by positivity) (by positivity)) h3 (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have hleft : ‖∫ y in (-U)..U, G (σ₁ + y * I)‖ ≤ K * (P * e) * (|C₀| * L) * π := by
      set c1 := K * (P * e) * (|C₀| * L)
      calc ‖∫ y in (-U)..U, G (σ₁ + y * I)‖ ≤ ∫ y in (-U)..U, c1 * (1 + y ^ 2)⁻¹ :=
            intervalIntegral.norm_integral_le_of_norm_le (by linarith)
              (Eventually.of_forall fun y hy => hleftpt y (abs_le.2 ⟨hy.1.le, hy.2⟩))
              ((integrable_inv_one_add_sq.const_mul _).intervalIntegrable)
        _ ≤ ∫ y, c1 * (1 + y ^ 2)⁻¹ := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul _)
              (Eventually.of_forall fun y => by positivity)
        _ = c1 * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
    -- (3) the horizontal sides
    have hae : ∀ᵐ x : ℝ, x ≠ 1 := by
      rw [ae_iff]; simp
    have hhor : ∀ v : ℝ, |v| = U → ‖∫ x in σ₁..2, G (x + v * I)‖ ≤ 32 * K * |C₀| * L := by
      intro v hv
      set c3 := K / U ^ 4 * P ^ 2 * (|C₀| * L) with hc3
      have hpt : ∀ᵐ x : ℝ, x ∈ Set.uIoc σ₁ 2 → ‖G (x + v * I)‖ ≤ c3 := by
        filter_upwards [hae] with x hx1 hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        have h1 := (hK (x + v * I) (by simp; linarith [hx.1]) (by simp; linarith [hx.2])).2
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
          zero_add] at h1
        have hv4 : v ^ 4 = U ^ 4 := by rw [← hv]; exact (Even.pow_abs ⟨2, rfl⟩ v).symm
        rw [hv4] at h1
        have hF : ‖mellin f (x + v * I)‖ ≤ K / U ^ 4 := by
          rw [le_div_iff₀ (by positivity)]; exact h1
        have hw1 : (x : ℂ) + v * I + t * I ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this; exact hx1 this
        have h3 := (hreg ((x : ℂ) + v * I + t * I) (by simp; linarith [hx.1]) (by
          simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
            zero_add]
          calc |v + t| ≤ |v| + |t| := abs_add_le _ _
            _ ≤ T := by linarith) hw1).2
        simp only [hG, hHh, Function.update_of_ne hw1, norm_mul, hcpow]
        have hre : ((x : ℂ) + v * I).re = x := by simp
        rw [hre]
        have hPx : P ^ x ≤ P ^ 2 := by
          rw [show P ^ 2 = P ^ (2:ℝ) by norm_cast]
          exact Real.rpow_le_rpow_of_exponent_le hP1 hx.2
        exact mul_le_mul (mul_le_mul hF hPx (by positivity) (by positivity)) h3 (norm_nonneg _)
                (by positivity)
      calc ‖∫ x in σ₁..2, G (x + v * I)‖ ≤ c3 * |2 - σ₁| :=
            intervalIntegral.norm_integral_le_of_norm_le_const_ae hpt
        _ ≤ c3 * 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [abs_of_pos (by linarith)]; linarith
        _ ≤ 32 * K * |C₀| * L := by
            rw [hc3, hU]
            have hP2 : P ^ 2 ≤ T ^ 4 := by
              have : P ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hP0.le hPT 2
              have : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
            have hT4 : 0 < (T / 2) ^ 4 := by positivity
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hT4]
            have hKCL : 0 ≤ K * (|C₀| * L) := by positivity
            nlinarith
    have htop := hhor U (abs_of_pos (by linarith))
    have hbot := hhor (-U) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hbot' : ∫ x in σ₁..2, G (x - U * I) = ∫ x in σ₁..2, G (x + (-U : ℝ) * I) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      congr 1; push_cast; ring
    rw [← hbot'] at hbot
    -- (4) assemble
    calc ‖∫ y, g y‖ ≤ ‖∫ y in (-U)..U, g y‖ + ‖∫ y in (Set.Ioc (-U) U)ᶜ, g y‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (K * (P * e) * (|C₀| * L) * π + 32 * K * |C₀| * L + 32 * K * |C₀| * L) +
            8 * K * π * |B| := by
          gcongr
          linarith
      _ ≤ Cbig * E := by
          simp only [Cbig, hE]
          have h1 : 0 ≤ K * π * |C₀| := by positivity
          have h2 : 0 ≤ K * |C₀| := by positivity
          have h3 : 0 ≤ K * π * |B| := by positivity
          nlinarith
      _ ≤ (Ctriv + Cbig) * E := by nlinarith

/-- **Crux leaf V6 (small `P`).**  For `a P < 1`, `P ≤ 1/a` is bounded, the sum has `n ≤ b/a`
terms, and both sides are `O(1)` uniformly in `t` (`‖n^{−it}‖ = 1`, `‖P^{1−it}‖ = P`,
`mellin_strip_bound`).  Confidence 98%. -/
theorem smoothTwist_smallP {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b) :
    ∃ C : ℝ, ∀ P t : ℝ, 0 < P → a * P < 1 →
      ‖smoothTwist f P t - mellin f (1 - t * I) * (P : ℂ) ^ (1 - t * I)‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf 0).continuous.continuousOn
  have hMf : ∀ x, ‖f x‖ ≤ |M| := by
    intro x
    by_cases hx : f x = 0
    · rw [hx, norm_zero]; exact abs_nonneg _
    · exact (hM x (hs x hx)).trans (le_abs_self _)
  obtain ⟨K0, hK0⟩ := mellin_strip_bound (hf 0).continuous ha hab hs 1 1
  set N : ℕ := ⌈b / a⌉₊ + 1
  refine ⟨(N : ℝ) * (N * |M|) + |K0| * (1 / a), fun P t hP haP => ?_⟩
  have hPa : P < 1 / a := by rw [lt_div_iff₀ ha]; linarith
  have hzero : ∀ n ∉ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℂ) *
      (n : ℂ) ^ (-((t : ℂ) * I)) * f (n / P) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have : f (n / P) = 0 := by
      by_contra h
      have h2 := (hs _ h).2
      rw [div_le_iff₀ hP] at h2
      have hN : (b / a : ℝ) + 1 ≤ N := by
        simp only [N]; push_cast; linarith [Nat.le_ceil (b / a)]
      have hb : b * P < b / a := by
        rw [lt_div_iff₀ ha]; nlinarith [le_trans ha.le hab]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp [this]
  have hsum : ‖smoothTwist f P t‖ ≤ N * (N * |M|) := by
    rw [smoothTwist, tsum_eq_sum hzero]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range N, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          (n : ℂ) ^ (-((t : ℂ) * I)) * f (n / P)‖ ≤ ∑ _n ∈ Finset.range N, (N * |M|) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_range] at hn
          rcases Nat.eq_zero_or_pos n with rfl | hn0
          · simp; positivity
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_natCast_cpow_of_pos hn0]
          simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            neg_zero, Real.rpow_zero, mul_one]
          have hΛ : ArithmeticFunction.vonMangoldt n ≤ N := by
            have := ArithmeticFunction.vonMangoldt_le_log (n := n)
            have h2 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by exact_mod_cast hn0)).trans
              (by linarith)
            have h3 : (n : ℝ) ≤ N := by exact_mod_cast hn.le
            linarith
          exact mul_le_mul hΛ (hMf _) (norm_nonneg _) (by positivity)
      _ = N * (N * |M|) := by simp
  have hmain : ‖mellin f (1 - t * I) * (P : ℂ) ^ (1 - t * I)‖ ≤ |K0| * (1 / a) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hP]
    have h1 := hK0 (1 - t * I) (by simp) (by simp)
    simp only [sub_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, sub_zero, Real.rpow_one]
    exact mul_le_mul (h1.trans (le_abs_self _)) hPa.le hP.le (abs_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add hsum hmain)

/-- **Edge: VK region ⇒ Lemma VK.**  Mellin inversion on `Re s = 1 + 1/log P`, shift to
`σ₁ = 1 − (log T)^{−2/3−ε}` inside the region, residue `mellin f (1 − it) P^{1−it}` at `s = 1 − it`,
truncate at height `T/2` using the decay of `mellin f`.  PNT+'s smoothed-Chebyshev contour code
(`MediumPNT`) is this argument at `t = 0` with the classical region. -/
theorem smoothPrimeSumVK_of_VKZ (h : VKZeroFreeLogDeriv) : SmoothPrimeSumVK := by
  intro f hf hc ht ε hε
  obtain ⟨a, b, ha, hab, hs⟩ := exists_support_Icc hc ht
  obtain ⟨C5, h5⟩ := vertical_integral_bound h hf ha hab hs ε hε
  obtain ⟨C6, h6⟩ := smoothTwist_smallP hf ha hab hs
  refine ⟨|C5| / (2 * π) + |C6|, fun P T t hP hT hPT ht => ?_⟩
  set E := P * Real.exp (-(Real.log P / Real.log T ^ ((2 : ℝ) / 3 + ε))) * Real.log T + 1
  have hE : 1 ≤ E := by
    have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have : 0 ≤ P * Real.exp (-(Real.log P / Real.log T ^ ((2 : ℝ) / 3 + ε))) * Real.log T := by
      positivity
    linarith
  have hπ : 0 < 2 * π := by positivity
  change ‖smoothTwist f P t - _‖ ≤ _
  rcases le_or_gt 1 (a * P) with haP | haP
  · rw [smoothTwist_sub_main_eq hf ha hab hs haP t, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := h5 P T t hP hT hPT ht
    calc 1 / (2 * π) * ‖∫ y : ℝ, _‖ ≤ 1 / (2 * π) * (C5 * E) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 / (2 * π) * (|C5| * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
            (by positivity)
      _ = |C5| / (2 * π) * E := by ring
      _ ≤ (|C5| / (2 * π) + |C6|) * E := by
          apply mul_le_mul_of_nonneg_right _ (by linarith); linarith [abs_nonneg C6]
  · have := h6 P t (by linarith) haP
    calc _ ≤ C6 := this
      _ ≤ |C6| * 1 := by rw [mul_one]; exact le_abs_self _
      _ ≤ (|C5| / (2 * π) + |C6|) * E := by
          apply mul_le_mul _ hE zero_le_one (by positivity)
          linarith [show 0 ≤ |C5| / (2 * π) by positivity]

/-- **Control 3d, as a teeth test against the node:** Lemma VK and MR16's normalisation cannot both
hold.  Their main terms differ by `|mellin f (1 − i)| P / √2` at `t = 1`, `T = P`, which is `≍ P` for
a bump `f` near `1`, while both error terms are `o(P)`.  (Unconditional falsity would need Lemma VK
itself, so the test is stated relative to the node.) -/
theorem not_smoothPrimeSumVKMRNorm_of_VK (h : SmoothPrimeSumVK) : ¬ SmoothPrimeSumVKMRNorm := by
  intro hMR
  let b : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  set F : ℝ → ℂ := fun x => ((b x : ℝ) : ℂ) with hF
  have hsupp : ∀ x, x ∉ Set.Ioo (1/2 : ℝ) (3/2) → F x = 0 := by
    intro x hx
    have hr : b.rOut = 1/2 := rfl
    have : x ∉ Function.support b := by
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt, hr]; intro h; apply hx; constructor <;> linarith [h.1, h.2]
    simp [hF, Function.notMem_support.1 this]
  have hcos : ∀ x ∈ Set.Ioo (1/2 : ℝ) (3/2), 0 < Real.cos (Real.log x) := by
    intro x hx
    apply Real.cos_pos_of_mem_Ioo
    have h1 : Real.log x < Real.log (3/2) := Real.log_lt_log (by linarith [hx.1]) hx.2
    have h2 : Real.log (1/2) < Real.log x := Real.log_lt_log (by norm_num) hx.1
    have h3 : Real.log (3/2) < 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num); linarith
    have h4 : -1 < Real.log (1/2) := by
      rw [one_div, Real.log_inv]; have := Real.log_two_lt_d9; linarith
    constructor <;> linarith [Real.pi_gt_three]
  have hre : ∀ x : ℝ, 0 < x → (((x : ℂ) ^ ((1 - I) - 1)) • F x).re = Real.cos (Real.log x) * b x := by
    intro x hx
    rw [show (1 - I) - 1 = -I by ring, smul_eq_mul, hF]
    simp only
    rw [Complex.re_mul_ofReal, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
      ← Complex.ofReal_log hx.le, Complex.exp_re]
    simp
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) ^ ((1 - I) - 1)) • F x) (Set.Icc (1/2) (3/2)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    refine ContinuousAt.smul (f := fun x : ℝ => (x : ℂ) ^ ((1 - I) - 1)) (g := fun x => F x) ?_ ?_
    · exact continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1]))
    · exact (Complex.continuous_ofReal.comp b.continuous).continuousAt
  have hint : IntegrableOn (fun x : ℝ => ((x : ℂ) ^ ((1 - I) - 1)) • F x) (Set.Ioi 0) := by
    refine (hcont.integrableOn_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi fun x hx => ?_
    rw [hsupp x (fun h => hx.2 ⟨h.1.le, h.2.le⟩), smul_zero]
  have key : 0 < (mellin F (1 - I)).re := by
    rw [mellin]; show 0 < @RCLike.re ℂ _ _; rw [← integral_re hint]; show 0 < ∫ x in Set.Ioi (0:ℝ), (((x : ℂ) ^ ((1 - I) - 1)) • F x).re
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hre x (Set.mem_Ioi.mp hx))]
    have hg0 : ∀ x ∉ Set.Ioo (1/2 : ℝ) (3/2), Real.cos (Real.log x) * b x = 0 := by
      intro x hx
      have := hsupp x hx; simp only [hF, Complex.ofReal_eq_zero] at this; simp [this]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc (1/2 : ℝ) (3/2)) measurableSet_Ioi
      (fun x hx => Set.mem_Ioi.mpr (show (0:ℝ) < x by linarith [hx.1])) (fun x hx => hg0 x (fun h => hx.2 ⟨h.1, h.2.le⟩)),
      ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) (by norm_num)
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.mul _ b.continuous.continuousAt
      have : 0 < x := by
        rw [Set.uIcc_of_le (by norm_num)] at hx; linarith [hx.1]
      exact Real.continuous_cos.continuousAt.comp (Real.continuousAt_log this.ne')
    · apply mul_pos (hcos x hx)
      apply b.pos_of_mem_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hr : b.rOut = 1/2 := rfl
      rw [hr]; constructor <;> linarith [hx.1, hx.2]
  set M := mellin F (1 - I) with hM
  set m := M.re
  have hFs : ∀ k : ℕ, ContDiff ℝ k F := fun k => Complex.ofRealCLM.contDiff.comp b.contDiff
  have hFc : HasCompactSupport F := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hFt : tsupport F ⊆ Set.Ioi 0 := by
    intro x hx
    by_contra hx0
    have : x ∉ tsupport F := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [Iio_mem_nhds (show x < 1/2 by simp at hx0; linarith)] with y hy
      exact hsupp y (fun h => by simp at hy; linarith [h.1])
    exact this hx
  obtain ⟨C1, hC1⟩ := h F hFs hFc hFt (1/6) (by norm_num)
  obtain ⟨C2, hC2⟩ := hMR F hFs hFc hFt (1/6) (by norm_num)
  set C := |C1| + |C2| with hC
  have hC0 : 0 ≤ C := by positivity
  -- the error term, divided by `P`, tends to zero
  have hlim : Tendsto (fun P : ℝ => Real.exp (-(Real.log P ^ ((1:ℝ)/6))) * Real.log P + 1 / P) atTop (nhds 0) := by
    have hu : Tendsto (fun P : ℝ => Real.log P ^ ((1:ℝ)/6)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
    have h6 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hu
    have h1 : Tendsto (fun P : ℝ => Real.exp (-(Real.log P ^ ((1:ℝ)/6))) * Real.log P) atTop (nhds 0) := by
      refine h6.congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with P hP
      have hL : 0 ≤ Real.log P := Real.log_nonneg hP
      simp only [Function.comp]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; norm_num; ring
    have h2 : Tendsto (fun P : ℝ => 1 / P) atTop (nhds 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    simpa using h1.add h2
  have hev := hlim.eventually (gt_mem_nhds (show 0 < m / (2 * (C + 1)) by positivity))
  obtain ⟨P, hP, hP3⟩ := (hev.and (eventually_ge_atTop (3:ℝ))).exists
  have e1 := hC1 P P 1 (by linarith) hP3 le_rfl (by norm_num; linarith)
  have e2 := hC2 P P 1 (by linarith) hP3 le_rfl (by norm_num; linarith)
  have hL : 1 < Real.log P := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hexp : Real.log P / Real.log P ^ ((2:ℝ)/3 + 1/6) = Real.log P ^ ((1:ℝ)/6) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add (by linarith)]; norm_num
  rw [hexp] at e1 e2
  simp only [Complex.ofReal_one, one_mul] at e1 e2
  set E := P * Real.exp (-(Real.log P ^ ((1:ℝ)/6))) * Real.log P + 1
  have hE0 : 0 ≤ E := by positivity
  set S := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-I) * F (n / P)
  set W := M * (P : ℂ) ^ (1 - I)
  have hdiff : ‖W - W / (1 - I)‖ ≤ C * E := by
    calc ‖W - W / (1 - I)‖ = ‖(S - W / (1 - I)) - (S - W)‖ := by congr 1; ring
      _ ≤ ‖S - W / (1 - I)‖ + ‖S - W‖ := norm_sub_le _ _
      _ ≤ C2 * E + C1 * E := add_le_add e2 e1
      _ ≤ |C2| * E + |C1| * E := add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hE0)
          (mul_le_mul_of_nonneg_right (le_abs_self _) hE0)
      _ = C * E := by ring
  have hW : ‖W‖ = ‖M‖ * P := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp
  have h1i : (1 - I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hfac : W - W / (1 - I) = W * (-I / (1 - I)) := by
    field_simp; ring
  have hnorm : 1 / 2 ≤ ‖-I / (1 - I)‖ := by
    rw [norm_div, norm_neg, Complex.norm_I]
    have : ‖(1:ℂ) - I‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
    have hpos : 0 < ‖(1:ℂ) - I‖ := norm_pos_iff.2 (by simpa using h1i)
    rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
  have hMm : m ≤ ‖M‖ := Complex.re_le_norm M
  rw [hfac, norm_mul, hW] at hdiff
  have hP0 : 0 < P := by linarith
  have : m * P / 2 ≤ C * E := by
    calc m * P / 2 ≤ ‖M‖ * P * (1 / 2) := by nlinarith
      _ ≤ ‖M‖ * P * ‖-I / (1 - I)‖ := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ ≤ C * E := hdiff
  have hE : E = P * (Real.exp (-(Real.log P ^ ((1:ℝ)/6))) * Real.log P + 1 / P) := by
    field_simp; ring
  rw [hE] at this
  have hlt := hP
  set g := Real.exp (-(Real.log P ^ ((1:ℝ)/6))) * Real.log P + 1 / P
  have : m / 2 ≤ C * g := by nlinarith
  have hg : C * g < m / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith [show 0 ≤ g by positivity]
  linarith

/-! ## The construction (PROOF §2) -/

/-- An admissible cutoff: smooth, values in `[0, 1]`, support in `[1 − δ/2, 1 − δ/4]`, and `= 1` on
`J_δ = [1 − 7δ/16, 1 − 5δ/16]`. -/
def Admissible (δ : ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k g) ∧ (∀ u, 0 ≤ g u ∧ g u ≤ 1) ∧
    (∀ u, g u ≠ 0 → 1 - δ / 2 ≤ u ∧ u ≤ 1 - δ / 4) ∧
    (∀ u, 1 - 7 * δ / 16 ≤ u → u ≤ 1 - 5 * δ / 16 → g u = 1)

/-- The witness coefficient `a_m = (1/log Z) ∑_{m = pq, √Z ≤ q ≤ (1+2δ)√Z} (log p) g(p/√Z)`, the sum
over primes `p ∣ m` with `m / p` prime. -/
noncomputable def coeffA (δ : ℝ) (g : ℝ → ℝ) (Z : ℝ) (m : ℕ) : ℝ :=
  (∑ p ∈ m.primeFactors,
      if (m / p).Prime ∧ √Z ≤ ((m / p : ℕ) : ℝ) ∧ ((m / p : ℕ) : ℝ) ≤ (1 + 2 * δ) * √Z
      then Real.log p * g (p / √Z) else 0) / Real.log Z

/-- `S(x, h) = ∑_{x ≤ m ≤ x + h} a_m` over integers `m`. -/
noncomputable def shortSum (a : ℕ → ℝ) (x h : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m

/-- `X = (1 − δ/2) Z`. -/
noncomputable def paramX (δ Z : ℝ) : ℝ := (1 - δ / 2) * Z

/-- `h = (δ/4) √Z`. -/
noncomputable def paramH (δ Z : ℝ) : ℝ := δ / 4 * √Z

/-- `h₁ = ⌊h/2⌋ − 1`. -/
noncomputable def paramH1 (δ Z : ℝ) : ℝ := (⌊paramH δ Z / 2⌋₊ : ℝ) - 1

/-- `T₀ = exp(κ (log Z)^{1/10})` (the `MediumPNT` choice). -/
noncomputable def paramT0 (κ Z : ℝ) : ℝ := Real.exp (κ * Real.log Z ^ ((1 : ℝ) / 10))

/-- `h₂ = X / T₀³`. -/
noncomputable def paramH2 (δ κ Z : ℝ) : ℝ := paramX δ Z / paramT0 κ Z ^ 3

/-- The variance `D = (1/X) ∫_X^{2X} (S₁(x)/h₁ − S₂(x)/h₂)² dx`. -/
noncomputable def variance (δ κ : ℝ) (g : ℝ → ℝ) (Z : ℝ) : ℝ :=
  (1 / paramX δ Z) * ∫ x in (paramX δ Z)..(2 * paramX δ Z),
    (shortSum (coeffA δ g Z) x (paramH1 δ Z) / paramH1 δ Z -
      shortSum (coeffA δ g Z) x (paramH2 δ κ Z) / paramH2 δ κ Z) ^ 2

/-- The bad `n` in the window `[Z + h, (1 + δ/2) Z]`. -/
def badWindow (δ Z : ℝ) : Set ℕ :=
  {n | Z + paramH δ Z ≤ n ∧ (n : ℝ) ≤ (1 + δ / 2) * Z ∧ (F n : ℝ) < n + (1 - δ) * √n}

/-! ## Measure-theoretic helpers for the short sums -/

theorem measurable_shortSum (a : ℕ → ℝ) (h : ℝ) : Measurable fun x => shortSum a x h := by
  have hf : Measurable fun p : ℕ × ℕ => ∑ m ∈ Finset.Icc p.1 p.2, a m := measurable_of_countable _
  exact hf.comp (measurable_id.nat_ceil.prodMk (measurable_id.add_const h).nat_floor)

theorem abs_shortSum_le (a : ℕ → ℝ) {h U x : ℝ} (hx : x ≤ U) (hh : 0 ≤ h) :
    |shortSum a x h| ≤ ∑ m ∈ Finset.range (⌊U + h⌋₊ + 1), |a m| := by
  unfold shortSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    have := Nat.floor_le_floor (show x + h ≤ U + h by linarith)
    omega
  · intros; exact abs_nonneg _

theorem integrableOn_sq_shortSum (a : ℕ → ℝ) {h₁ h₂ L U : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    IntegrableOn (fun x => (shortSum a x h₁ / h₁ - shortSum a x h₂ / h₂) ^ 2) (Set.Ioc L U) := by
  set B₁ := ∑ m ∈ Finset.range (⌊U + h₁⌋₊ + 1), |a m|
  set B₂ := ∑ m ∈ Finset.range (⌊U + h₂⌋₊ + 1), |a m|
  refine Measure.integrableOn_of_bounded (M := (|B₁ / h₁| + |B₂ / h₂|) ^ 2) measure_Ioc_lt_top.ne
    ((((measurable_shortSum a h₁).div_const _).sub
      ((measurable_shortSum a h₂).div_const _)).pow_const 2).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have e1 := abs_shortSum_le a hx.2 hh₁
  have e2 := abs_shortSum_le a hx.2 hh₂
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right (e1.trans (le_abs_self _)) (abs_nonneg _)
  · rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right (e2.trans (le_abs_self _)) (abs_nonneg _)

/-! ## Wiring -/

/-- **W0.** An admissible cutoff exists (e.g. from `ContDiffBump`). -/
theorem exists_admissible {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) : ∃ g, Admissible δ g := by
  let f : ContDiffBump (1 - 3 * δ / 8 : ℝ) :=
    ⟨δ / 16, δ / 8, by positivity, by linarith⟩
  refine ⟨f, fun k => f.contDiff, fun u => ⟨f.nonneg, f.le_one⟩, fun u hu => ?_, fun u h1 h2 => ?_⟩
  · have : u ∈ Function.support f := hu
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
    have hr : f.rOut = δ / 8 := rfl
    rw [hr] at this
    constructor <;> linarith [this.1, this.2]
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hr : f.rIn = δ / 16 := rfl
    rw [hr]
    constructor <;> linarith

/-- **W1 (Lemma 1).**  A balanced semiprime witness in `[n − h, n − 1]` gives
`F(n) ≥ n + (1 − δ)√n`. -/
theorem witness_margin {δ Z : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hZ : 1 < Z) {g : ℝ → ℝ}
    (hg : Admissible δ g) {n m : ℕ} (hn : Z + paramH δ Z ≤ n) (hn' : (n : ℝ) ≤ (1 + δ / 2) * Z)
    (hm : (n : ℝ) - paramH δ Z ≤ m) (hmn : m < n) (ha : coeffA δ g Z m ≠ 0) :
    (n : ℝ) + (1 - δ) * √n ≤ F n := by
  have hsZ : 0 < √Z := Real.sqrt_pos.2 (by linarith)
  unfold coeffA at ha
  obtain ⟨p, hpm, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.1 ha).1
  split_ifs at hp with hq <;> [skip; exact absurd rfl hp]
  obtain ⟨hqp, hq1, hq2⟩ := hq
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
  have hgp : g (p / √Z) ≠ 0 := right_ne_zero_of_mul hp
  obtain ⟨hp1, hp2⟩ := hg.2.2.1 _ hgp
  rw [le_div_iff₀ hsZ] at hp1
  rw [div_le_iff₀ hsZ] at hp2
  set q := m / p with hqdef
  have hmpq : m = p * q := (Nat.mul_div_cancel' hpd).symm
  have hpq : (p : ℝ) < q := by nlinarith
  have hpq' : p < q := by exact_mod_cast hpq
  have hmin : m.minFac = p := by
    have hm1 : m ≠ 1 := fun h => by
      rw [hmpq] at h; exact hpp.ne_one (Nat.eq_one_of_mul_eq_one_right h)
    have hmp := Nat.minFac_prime hm1
    have hdvd : m.minFac ∣ p * q := hmpq ▸ Nat.minFac_dvd m
    rcases (Nat.Prime.dvd_mul hmp).1 hdvd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hmp hpp).1 h
    · have := (Nat.prime_dvd_prime_iff_eq hmp hqp).1 h
      have := Nat.minFac_le_of_dvd hpp.two_le hpd
      omega
  have hcomp : Composite m := by
    refine ⟨by rw [hmpq]; nlinarith [hpp.two_le, hqp.two_le], fun hmP => ?_⟩
    have := (Nat.prime_mul_iff.1 (hmpq ▸ hmP))
    rcases this with ⟨-, h⟩ | ⟨-, h⟩
    · exact hqp.ne_one h
    · exact hpp.ne_one h
  have hF := add_minFac_le_F hmn hcomp
  rw [hmin] at hF
  have hF' : (m : ℝ) + p ≤ F n := by exact_mod_cast hF
  -- √n ≤ (1 + δ/4) √Z
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hsn : √(n : ℝ) ≤ (1 + δ / 4) * √Z := by
    rw [show (1 + δ / 4) * √Z = √((1 + δ / 4) ^ 2 * Z) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
    apply Real.sqrt_le_sqrt
    have : 0 ≤ δ ^ 2 * Z := mul_nonneg (sq_nonneg δ) (by linarith)
    nlinarith
  unfold paramH at hm
  have : (1 - δ) * √(n : ℝ) ≤ (1 - δ) * ((1 + δ / 4) * √Z) :=
    mul_le_mul_of_nonneg_left hsn (by linarith)
  have hd2 : 0 ≤ δ ^ 2 * √Z := by positivity
  nlinarith

/-- **W2 (Lemma 2 + Chebyshev).**  If the long average is `≥ μ` on `[Z, (1 + δ/2) Z]`, the bad `n` in
the window number at most `2 X D / μ²`. -/
theorem card_badWindow_le {δ κ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    {g : ℝ → ℝ} (hg : Admissible δ g) :
    ∀ᶠ Z : ℝ in atTop, ∀ μ : ℝ, 0 < μ →
      (∀ x, Z ≤ x → x ≤ (1 + δ / 2) * Z →
        μ ≤ shortSum (coeffA δ g Z) x (paramH2 δ κ Z) / paramH2 δ κ Z) →
      ((badWindow δ Z).ncard : ℝ) ≤ 2 * paramX δ Z * variance δ κ g Z / μ ^ 2 := by
  have hsq : Tendsto (fun Z : ℝ => δ / 4 * √Z) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop 1, hsq.eventually_ge_atTop 2] with Z hZ hh μ hμ hlong
  set h := paramH δ Z with hhdef
  have hh' : 2 ≤ h := hh
  set X := paramX δ Z with hX
  have hX0 : 0 < X := by rw [hX, paramX]; nlinarith
  set f := fun x => (shortSum (coeffA δ g Z) x (paramH1 δ Z) / paramH1 δ Z -
      shortSum (coeffA δ g Z) x (paramH2 δ κ Z) / paramH2 δ κ Z) ^ 2 with hf
  have hH1 : paramH1 δ Z ≤ h / 2 - 1 := by
    unfold paramH1; have := Nat.floor_le (show 0 ≤ paramH δ Z / 2 by linarith); linarith
  have hH1' : 0 ≤ paramH1 δ Z := by
    unfold paramH1
    have : (1 : ℝ) ≤ ⌊paramH δ Z / 2⌋₊ := by
      have : 1 ≤ ⌊paramH δ Z / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    linarith
  have hH2 : 0 ≤ paramH2 δ κ Z := by unfold paramH2; rw [← hX]; exact div_nonneg hX0.le (by unfold paramT0; positivity)
  -- the bad set is finite
  classical
  set N := ⌊(1 + δ / 2) * Z⌋₊ + 1
  set T := (Finset.range N).filter (· ∈ badWindow δ Z)
  have hBT : badWindow δ Z = ↑T := by
    ext n; simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · intro hn; refine ⟨?_, hn⟩
      have := Nat.le_floor hn.2.1; omega
    · exact fun h => h.2
  rw [hBT, Set.ncard_coe_finset]
  -- unit intervals
  set J : ℕ → Set ℝ := fun n => Set.Ico ((n : ℝ) - h) ((n : ℝ) - h + 1)
  have hJ : ∀ n ∈ T, ∀ x ∈ J n, μ ^ 2 ≤ f x ∧ X < x ∧ x ≤ 2 * X := by
    intro n hn x hx
    obtain ⟨hn1, hn2, hn3⟩ := (Finset.mem_filter.1 hn).2
    obtain ⟨hx1, hx2⟩ := hx
    have hxZ : Z ≤ x := by linarith
    have hxZ' : x ≤ (1 + δ / 2) * Z := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have hS1 : shortSum (coeffA δ g Z) x (paramH1 δ Z) = 0 := by
        unfold shortSum
        refine Finset.sum_eq_zero fun m hm => ?_
        by_contra ha
        rw [Finset.mem_Icc] at hm
        have hm1 : x ≤ m := (Nat.ceil_le).1 hm.1
        have hm2 : (m : ℝ) ≤ x + paramH1 δ Z :=
          (Nat.le_floor_iff (by linarith)).1 hm.2
        have hmn : m < n := by
          have : (m : ℝ) < n := by linarith
          exact_mod_cast this
        have := witness_margin hδ hδ' hZ hg hn1 hn2 (by linarith) hmn ha
        linarith
      have := hlong x hxZ hxZ'
      simp only [hf, hS1, zero_div, zero_sub, neg_sq]
      exact pow_le_pow_left₀ hμ.le this 2
    · have : X < Z := by rw [hX, paramX]; nlinarith
      linarith
    · have : (1 + δ / 2) * Z ≤ 2 * X := by rw [hX, paramX]; nlinarith
      linarith
  have hdisj : Set.Pairwise (↑T) (Function.onFun Disjoint J) := by
    intro n _ m _ hnm
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hnm with h | h
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
  have hint := integrableOn_sq_shortSum (coeffA δ g Z) (L := X) (U := 2 * X) hH1' hH2
  have hsub : (⋃ n ∈ T, J n) ⊆ Set.Ioc X (2 * X) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨n, hn, hx⟩ := hx
    exact ⟨(hJ n hn x hx).2.1, (hJ n hn x hx).2.2⟩
  have hfnn : ∀ x, 0 ≤ f x := fun x => sq_nonneg _
  have key : (T.card : ℝ) * μ ^ 2 ≤ ∫ x in X..(2 * X), f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc (T.card : ℝ) * μ ^ 2 = ∑ n ∈ T, μ ^ 2 * volume.real (J n) := by
          rw [Finset.sum_congr rfl fun n _ => by
            rw [show volume.real (J n) = 1 by
              simp only [J, Real.volume_real_Ico]; rw [max_eq_left (by linarith)]; ring, mul_one]]
          simp [mul_comm]
      _ ≤ ∑ n ∈ T, ∫ x in J n, f x := Finset.sum_le_sum fun n hn =>
          setIntegral_ge_of_const_le_real measurableSet_Ico measure_Ico_lt_top.ne
            (fun x hx => (hJ n hn x hx).1) (hint.mono_set fun x hx => hsub (by
              simp only [Set.mem_iUnion]; exact ⟨n, hn, hx⟩))
      _ = ∫ x in ⋃ n ∈ T, J n, f x := (integral_biUnion_finset T (fun _ _ => measurableSet_Ico)
          hdisj fun n hn => hint.mono_set fun x hx => hsub (by
            simp only [Set.mem_iUnion]; exact ⟨n, hn, hx⟩)).symm
      _ ≤ ∫ x in Set.Ioc X (2 * X), f x :=
          setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => hfnn x)
            (Filter.Eventually.of_forall hsub)
  have hI0 : 0 ≤ ∫ x in X..(2 * X), f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => hfnn x
  unfold variance
  change (T.card : ℝ) ≤ 2 * X * (1 / X * ∫ x in X..(2 * X), f x) / μ ^ 2
  rw [show 2 * X * (1 / X * ∫ x in X..(2 * X), f x) = 2 * ∫ x in X..(2 * X), f x by
    field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Counting pairs `(p, q)` from below: a double sum over `m = p q` dominates the pair count. -/
theorem sum_pairs_le_sum_primeFactors (I P : Finset ℕ) (Q : ℕ → Finset ℕ) (T : ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) (hT : ∀ m p, 0 ≤ T m p) (hP : ∀ p ∈ P, 0 < p)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q p, p * q ∈ I ∧ p ∈ (p * q).primeFactors ∧ w p ≤ T (p * q) p) :
    ∑ p ∈ P, ((Q p).card : ℝ) * w p ≤ ∑ m ∈ I, ∑ p ∈ m.primeFactors, T m p := by
  classical
  set T' : ℕ → ℕ → ℝ := fun m p => if p ∈ m.primeFactors then T m p else 0
  have hT' : ∀ m p, 0 ≤ T' m p := fun m p => by simp only [T']; split_ifs <;> simp [hT]
  calc ∑ p ∈ P, ((Q p).card : ℝ) * w p ≤ ∑ p ∈ P, ∑ m ∈ I, T' m p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hinj : Set.InjOn (fun q => p * q) ↑(Q p) := fun a _ b _ h =>
          Nat.eq_of_mul_eq_mul_left (hP p hp) h
        calc ((Q p).card : ℝ) * w p = ∑ q ∈ Q p, w p := by simp
          _ ≤ ∑ q ∈ Q p, T' (p * q) p := Finset.sum_le_sum fun q hq => by
              simp only [T', ite_eq_left (hPQ p hp q hq).2.1]; exact (hPQ p hp q hq).2.2
          _ = ∑ m ∈ (Q p).image (fun q => p * q), T' m p := (Finset.sum_image (f := fun m => T' m p) hinj).symm
          _ ≤ ∑ m ∈ I, T' m p := Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => by
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm; exact (hPQ p hp q hq).1)
              (fun m _ _ => hT' m p)
    _ = ∑ m ∈ I, ∑ p ∈ P, T' m p := Finset.sum_comm
    _ ≤ ∑ m ∈ I, ∑ p ∈ m.primeFactors, T m p := Finset.sum_le_sum fun m _ => by
        simp only [T']
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          (fun p _ _ => hT m p)

/-- The primes in `(⌊y⌋, ⌊y + H⌋]`. -/
noncomputable def primesIn (y H : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊y + H⌋₊ \ Nat.primesLE ⌊y⌋₊

theorem card_primesIn {y H : ℝ} (hH : 0 ≤ H) :
    ((primesIn y H).card : ℝ) = (Nat.primeCounting ⌊y + H⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊ := by
  have hfl : ⌊y⌋₊ ≤ ⌊y + H⌋₊ := Nat.floor_le_floor (by linarith)
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊y + H⌋₊ := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hfl, hp.2⟩
  rw [primesIn, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

theorem mem_primesIn {y H : ℝ} {q : ℕ} (hy : 0 ≤ y) (h : q ∈ primesIn y H) :
    q.Prime ∧ y < q ∧ (q : ℝ) ≤ y + H := by
  rw [primesIn, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at h
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := h
  refine ⟨hq2, ?_, ?_⟩
  · have : ⌊y⌋₊ < q := by by_contra hh; exact hq3 ⟨by omega, hq2⟩
    exact (Nat.floor_lt hy).1 this
  · have hyH : 0 ≤ y + H := by
      by_contra hh; push Not at hh
      rw [Nat.floor_of_nonpos hh.le] at hq1; have := hq2.two_le; omega
    exact (Nat.le_floor_iff hyH).1 hq1

/-- `exp(−c (log y)^{1/10}) ≤ ε` for large `y`. -/
theorem eventually_exp_neg_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)) ≤ ε := by
  have hL : Tendsto (fun y : ℝ => c * Real.log y ^ ((1 : ℝ) / 10)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop).const_mul_atTop hc
  filter_upwards [hL.eventually_ge_atTop (-Real.log ε)] with y hy
  calc Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)) ≤ Real.exp (Real.log ε) :=
        Real.exp_le_exp.2 (by rw [neg_mul]; linarith)
    _ = ε := Real.exp_log hε

/-- The eventual size facts behind `longAverage_lower`. -/
theorem longAverage_eventually {c δ κ y₀ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hκ : 0 < κ) :
    ∀ᶠ Z : ℝ in atTop, 16 ≤ Z ∧ y₀ ≤ (1 - 7 * δ / 16) * √Z ∧
      Real.exp (-c * Real.log ((1 - 7 * δ / 16) * √Z) ^ ((1 : ℝ) / 10)) ≤ δ / 8 ∧
      2 ≤ Real.exp (c / 4 * Real.log Z ^ ((1 : ℝ) / 10)) ∧ 2 / δ ≤ paramT0 κ Z := by
  have ha : Tendsto (fun Z : ℝ => (1 - 7 * δ / 16) * √Z) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop (by linarith)
  have hL : Tendsto (fun Z : ℝ => Real.log Z ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hE : Tendsto (fun Z : ℝ => Real.exp (c / 4 * Real.log Z ^ ((1 : ℝ) / 10))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hL.const_mul_atTop (by positivity))
  have hT : Tendsto (fun Z : ℝ => paramT0 κ Z) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hL.const_mul_atTop hκ)
  filter_upwards [eventually_ge_atTop 16, ha.eventually_ge_atTop y₀,
    ha.eventually (eventually_exp_neg_le hc (show 0 < δ / 8 by positivity)),
    hE.eventually_ge_atTop 2, hT.eventually_ge_atTop (2 / δ)] with Z h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem half_rpow_tenth_le {Z y : ℝ} (hlZ : 0 ≤ Real.log Z)
    (hlogy : Real.log Z / 2 ≤ Real.log y) :
    Real.log Z ^ ((1 : ℝ) / 10) / 2 ≤ Real.log y ^ ((1 : ℝ) / 10) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 / 2 : ℝ) ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hr1 : 1 / 2 ≤ r := hr ▸ Real.self_le_rpow_of_le_one (by norm_num) (by norm_num)
    (by norm_num)
  have hL0 : 0 ≤ Real.log Z ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hlZ _
  calc Real.log Z ^ ((1 : ℝ) / 10) / 2 ≤ r * Real.log Z ^ ((1 : ℝ) / 10) := by
        linarith only [mul_le_mul_of_nonneg_right hr1 hL0]
    _ = (Real.log Z / 2) ^ ((1 : ℝ) / 10) := by
        rw [hr, div_eq_mul_inv (Real.log Z) 2, Real.mul_rpow hlZ (by norm_num), mul_comm]
        congr 1; norm_num
    _ ≤ Real.log y ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (div_nonneg hlZ (by norm_num)) hlogy (by norm_num)

set_option maxHeartbeats 1600000 in
/-- **The `q`-count for one `p`** in `longAverage_lower`. -/
theorem qcount_lower {c y₀ δ κ Z x : ℝ} {p : ℕ}
    (hS : ∀ y H : ℝ, y₀ ≤ y → y * Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)) ≤ H → H ≤ y →
      H / (2 * Real.log (2 * y)) ≤ (Nat.primeCounting ⌊y + H⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊)
    (hc : 0 < c) (hκ : 0 < κ) (hκc : κ ≤ c / 12) (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hZ : 16 ≤ Z)
    (hy₀ : y₀ ≤ (1 - 7 * δ / 16) * √Z) (hE2 : 2 ≤ Real.exp (c / 4 * Real.log Z ^ ((1 : ℝ) / 10)))
    (hT : 2 / δ ≤ paramT0 κ Z) (hx1 : Z ≤ x) (hx2 : x ≤ (1 + δ / 2) * Z)
    (hp1 : (1 - 7 * δ / 16) * √Z < p) (hp2 : (p : ℝ) ≤ (1 - 5 * δ / 16) * √Z) :
    paramH2 δ κ Z / (2 * p * Real.log Z) ≤ ((primesIn (x / p) (paramH2 δ κ Z / p)).card : ℝ) ∧
      ∀ q ∈ primesIn (x / p) (paramH2 δ κ Z / p), q.Prime ∧ √Z ≤ q ∧
        (q : ℝ) ≤ (1 + 2 * δ) * √Z ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊x + paramH2 δ κ Z⌋₊ := by
  have hZ0 : 0 < Z := by linarith
  have hsZ : 0 < √Z := Real.sqrt_pos.2 hZ0
  have hZsq : √Z * √Z = Z := Real.mul_self_sqrt hZ0.le
  have hs4 : 4 ≤ √Z := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hZ
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (by nlinarith) hp1
  have hT3 : paramT0 κ Z ^ 3 = Real.exp (3 * κ * Real.log Z ^ ((1 : ℝ) / 10)) := by
    rw [paramT0, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hT1 : 1 ≤ paramT0 κ Z := by
    rw [paramT0]
    exact Real.one_le_exp (mul_nonneg hκ.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
  set L := Real.log Z ^ ((1 : ℝ) / 10) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  set T0 := paramT0 κ Z with hT0
  set X := paramX δ Z with hX
  have hX0 : 0 < X := by rw [hX, paramX]; nlinarith
  set h2 := paramH2 δ κ Z with hh2
  have hh2' : h2 = X / T0 ^ 3 := rfl
  have hh20 : 0 < h2 := by rw [hh2']; positivity
  have hh2X : h2 ≤ X := by rw [hh2']; exact div_le_self hX0.le (one_le_pow₀ hT1)
  have hXZ : X ≤ Z := by rw [hX, paramX]; nlinarith
  have hh2δ : h2 ≤ δ / 2 * Z := by
    rw [hh2']
    have : X ≤ Z := by rw [hX, paramX]; nlinarith
    have h3 : 2 / δ ≤ T0 ^ 3 := hT.trans (le_self_pow₀ hT1 (by norm_num))
    rw [div_le_iff₀ (by positivity)]
    have : 2 / δ * δ = 2 := by field_simp
    nlinarith
  set y := x / p with hy
  set H := h2 / p with hH
  clear_value y H h2 X T0 L
  have hH0 : 0 < H := by rw [hH]; exact div_pos hh20 hp0
  have hyp : y * p = x := by rw [hy]; field_simp
  have hHp : H * p = h2 := by rw [hH]; field_simp
  have hlZp : 0 < Real.log Z := Real.log_pos (by linarith)
  -- `y ∈ [√Z, 2√Z]`
  have hy1 : √Z ≤ y := by
    rw [hy, le_div_iff₀ hp0]
    have : (p : ℝ) ≤ √Z := hp2.trans (by nlinarith)
    nlinarith
  have hy2 : y ≤ 2 * √Z := by
    rw [hy, div_le_iff₀ hp0]
    have : x ≤ 2 * √Z * ((1 - 7 * δ / 16) * √Z) := by
      have : 2 * √Z * ((1 - 7 * δ / 16) * √Z) = (2 - 7 * δ / 8) * Z := by
        linear_combination (2 - 7 * δ / 8) * hZsq
      rw [this]; nlinarith
    have : 2 * √Z * ((1 - 7 * δ / 16) * √Z) ≤ 2 * √Z * p :=
      mul_le_mul_of_nonneg_left hp1.le (by positivity)
    linarith
  have hy0 : 0 ≤ y := by linarith
  -- apply the short-interval PNT at `y`
  have hHy : H ≤ y := by
    rw [hH, hy]; exact div_le_div_of_nonneg_right (by linarith) hp0.le
  have hlow : y * Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)) ≤ H := by
    have hlogy : Real.log Z / 2 ≤ Real.log y := by
      have : Real.log √Z = Real.log Z / 2 := by rw [Real.log_sqrt hZ0.le]
      rw [← this]; exact Real.log_le_log hsZ hy1
    have hlZ : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
    have hLy : L / 2 ≤ Real.log y ^ ((1 : ℝ) / 10) := hL ▸ half_rpow_tenth_le hlZ hlogy
    have hEy : Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)) ≤ Real.exp (-(c / 2) * L) :=
      Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left hLy hc.le])
    have hkey : 2 * Real.exp (-(c / 2) * L) ≤ Real.exp (-(3 * κ * L)) := by
      have : Real.exp (c / 4 * L) ≤ Real.exp ((c / 2 - 3 * κ) * L) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hκc]) hL0)
      have h' := hE2.trans this
      have heq : Real.exp (-(c / 2) * L) * Real.exp ((c / 2 - 3 * κ) * L) =
          Real.exp (-(3 * κ * L)) := by rw [← Real.exp_add]; ring_nf
      have hm := mul_le_mul_of_nonneg_left h' (Real.exp_pos (-(c / 2) * L)).le
      linarith only [heq, hm]
    have hxX : x ≤ 2 * X := by
      rw [hX, paramX]; nlinarith only [hx2, hδ, hδ', hZ0]
    have hxE : x * Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10)) ≤ h2 := by
      rw [hh2', hT3, div_eq_mul_inv X, ← Real.exp_neg]
      calc x * Real.exp (-c * Real.log y ^ ((1 : ℝ) / 10))
          ≤ (2 * X) * Real.exp (-(c / 2) * L) :=
            mul_le_mul hxX hEy (Real.exp_pos _).le (by positivity)
        _ = X * (2 * Real.exp (-(c / 2) * L)) := by ring
        _ ≤ X * Real.exp (-(3 * κ * L)) := mul_le_mul_of_nonneg_left hkey hX0.le
    refine le_of_mul_le_mul_right ?_ hp0
    rw [hHp, mul_right_comm, hyp]; exact hxE
  have hcount := hS y H (hy₀.trans ((by nlinarith : (1 - 7 * δ / 16) * √Z ≤ √Z).trans hy1)) hlow hHy
  rw [← card_primesIn hH0.le] at hcount
  refine ⟨?_, fun q hq => ?_⟩
  · refine le_trans ?_ hcount
    have hlog2y : Real.log (2 * y) ≤ Real.log Z :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hlog2y0 : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
    rw [hH, div_div, div_le_div_iff₀ (mul_pos (mul_pos two_pos hp0) hlZp)
      (mul_pos hp0 (mul_pos two_pos hlog2y0))]
    have := mul_le_mul_of_nonneg_left hlog2y (show 0 ≤ h2 * (p * 2) by positivity)
    linarith
  · obtain ⟨hqp, hq1, hq2⟩ := mem_primesIn hy0 hq
    refine ⟨hqp, by linarith, ?_, ?_, ?_⟩
    · have : y + H ≤ (1 + 2 * δ) * √Z := by
        rw [hy, hH, ← add_div, div_le_iff₀ hp0]
        have : x + h2 ≤ (1 + δ) * Z := by nlinarith
        have : (1 + δ) * Z ≤ (1 + 2 * δ) * √Z * ((1 - 7 * δ / 16) * √Z) := by
          have : (1 + 2 * δ) * √Z * ((1 - 7 * δ / 16) * √Z) =
            (1 + 2 * δ) * (1 - 7 * δ / 16) * Z := by
            linear_combination (1 + 2 * δ) * (1 - 7 * δ / 16) * hZsq
          rw [this]; nlinarith
        have : 0 ≤ (1 + 2 * δ) * √Z := by positivity
        nlinarith
      linarith
    · apply Nat.ceil_le.2
      have : x < p * q := by
        have := mul_lt_mul_of_pos_right hq1 hp0
        rw [hyp] at this; linarith
      push_cast; linarith
    · apply Nat.le_floor
      have : (p : ℝ) * q ≤ x + h2 := by
        have := mul_le_mul_of_nonneg_left hq2 hp0.le
        have e : (p : ℝ) * (y + H) = x + h2 := by rw [← hyp, ← hHp]; ring
        rw [e] at this; exact this
      push_cast; linarith

set_option maxHeartbeats 1600000 in
/-- **W2′ (Lemma 3).**  For `κ` small against `MediumPNT`'s constant, the long average is
`≥ c₁ δ / log² Z` on `[Z, (1 + δ/2) Z]`. -/
theorem longAverage_lower (hPNT : MediumPNTStatement) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ g : ℝ → ℝ, Admissible δ g →
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ Z : ℝ in atTop, ∀ x, Z ≤ x → x ≤ (1 + δ / 2) * Z →
        c₁ * δ / Real.log Z ^ 2 ≤ shortSum (coeffA δ g Z) x (paramH2 δ κ Z) / paramH2 δ κ Z := by
  obtain ⟨c, hc, y₀, hS⟩ := shortIntervalPNT_of_mediumPNT hPNT
  refine ⟨c / 12, by positivity, fun κ hκ hκc g hg => ⟨1 / 128, by norm_num, ?_⟩⟩
  filter_upwards [longAverage_eventually (y₀ := y₀) hc hδ hδ' hκ] with Z ⟨hZ, hy₀, hEa, hE2, hT⟩
    x hx1 hx2
  have hZ0 : 0 < Z := by linarith
  have hsZ : 0 < √Z := Real.sqrt_pos.2 hZ0
  have hZsq : √Z * √Z = Z := Real.mul_self_sqrt hZ0.le
  have hs4 : 4 ≤ √Z := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hZ
  have hlZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hh20 : 0 < paramH2 δ κ Z := by
    unfold paramH2 paramX; exact div_pos (by nlinarith) (by unfold paramT0; positivity)
  set h2 := paramH2 δ κ Z with hh2
  set a := (1 - 7 * δ / 16) * √Z with ha
  set Ha := δ / 8 * √Z with hHa
  have ha0 : 0 < a := by rw [ha]; nlinarith
  have hHa0 : 0 < Ha := by positivity
  -- the `p`-count
  have hPc : Ha / (2 * Real.log (2 * a)) ≤ ((primesIn a Ha).card : ℝ) := by
    rw [card_primesIn hHa0.le]
    refine hS a Ha hy₀ ?_ (by rw [ha, hHa]; nlinarith)
    calc a * Real.exp (-c * Real.log a ^ ((1 : ℝ) / 10)) ≤ a * (δ / 8) :=
          mul_le_mul_of_nonneg_left hEa ha0.le
      _ ≤ Ha := by rw [ha, hHa]; nlinarith
  have hl2a : Real.log (2 * a) ≤ Real.log Z :=
    Real.log_le_log (by positivity) (by rw [ha]; nlinarith)
  have hl2a0 : 0 < Real.log (2 * a) := Real.log_pos (by rw [ha]; nlinarith)
  have hP' : δ * √Z / (16 * Real.log Z) ≤ ((primesIn a Ha).card : ℝ) := by
    refine le_trans ?_ hPc
    rw [div_le_div_iff₀ (by positivity) (by positivity), hHa]
    have := mul_le_mul_of_nonneg_left hl2a (show 0 ≤ δ * √Z by positivity)
    nlinarith
  -- the `log p` lower bound
  have hlogp : ∀ p ∈ primesIn a Ha, Real.log Z / 4 ≤ Real.log p := by
    intro p hp
    obtain ⟨-, hp1, -⟩ := mem_primesIn ha0.le hp
    have : √Z / 2 ≤ a := by rw [ha]; nlinarith
    have h1 : Real.log (√Z / 2) ≤ Real.log p := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div hsZ.ne' (by norm_num), Real.log_sqrt hZ0.le] at h1
    have : 4 * Real.log 2 ≤ Real.log Z := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by positivity) (by norm_num; linarith)
    linarith
  -- the double count
  set T : ℕ → ℕ → ℝ := fun m p =>
    if (m / p).Prime ∧ √Z ≤ ((m / p : ℕ) : ℝ) ∧ ((m / p : ℕ) : ℝ) ≤ (1 + 2 * δ) * √Z
    then Real.log p * g (p / √Z) else 0 with hTdef
  have hT0 : ∀ m p, 0 ≤ T m p := fun m p => by
    simp only [hTdef]; split_ifs
    · exact mul_nonneg (Real.log_natCast_nonneg p) (hg.2.1 _).1
    · exact le_rfl
  have hpair := sum_pairs_le_sum_primeFactors (Finset.Icc ⌈x⌉₊ ⌊x + h2⌋₊) (primesIn a Ha)
    (fun p => primesIn (x / p) (h2 / p)) T (fun p => Real.log p) hT0
    (fun p hp => by exact_mod_cast (mem_primesIn ha0.le hp).1.pos) (fun p hp q hq => by
      obtain ⟨hpp, hp1, hp2⟩ := mem_primesIn ha0.le hp
      have hp2' : (p : ℝ) ≤ (1 - 5 * δ / 16) * √Z := by
        have : a + Ha = (1 - 5 * δ / 16) * √Z := by rw [ha, hHa]; ring
        linarith
      obtain ⟨-, hQ⟩ := qcount_lower hS hc hκ hκc hδ hδ' hZ hy₀ hE2 hT hx1 hx2 hp1 hp2'
      obtain ⟨hqp, hq1, hq2, hq3, hq4⟩ := hQ q hq
      refine ⟨Finset.mem_Icc.2 ⟨hq3, hq4⟩, Nat.mem_primeFactors.2 ⟨hpp, dvd_mul_right p q,
        mul_ne_zero hpp.ne_zero hqp.ne_zero⟩, ?_⟩
      simp only [hTdef]
      rw [Nat.mul_div_cancel_left q hpp.pos, ite_eq_left ⟨hqp, hq1, hq2⟩]
      have : g (p / √Z) = 1 := hg.2.2.2 _ (by rw [le_div_iff₀ hsZ]; linarith)
        (by rw [div_le_iff₀ hsZ]; linarith)
      rw [this, mul_one])
  have hsum : ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h2⌋₊, ∑ p ∈ m.primeFactors, T m p =
      shortSum (coeffA δ g Z) x h2 * Real.log Z := by
    unfold shortSum coeffA
    rw [← Finset.sum_div, div_mul_cancel₀ _ hlZ.ne']
  rw [hsum] at hpair
  -- each `p` contributes at least `h2 / (8 √Z)`
  have hper : ∀ p ∈ primesIn a Ha, h2 / (8 * √Z) ≤
      ((primesIn (x / p) (h2 / p)).card : ℝ) * Real.log p := by
    intro p hp
    obtain ⟨hpp, hp1, hp2⟩ := mem_primesIn ha0.le hp
    have hp2' : (p : ℝ) ≤ (1 - 5 * δ / 16) * √Z := by
      have : a + Ha = (1 - 5 * δ / 16) * √Z := by rw [ha, hHa]; ring
      linarith
    have hp0 : (0 : ℝ) < p := by linarith
    have hpZ : (p : ℝ) ≤ √Z := hp2'.trans (by nlinarith)
    have hQc := (qcount_lower hS hc hκ hκc hδ hδ' hZ hy₀ hE2 hT hx1 hx2 hp1 hp2').1
    have hlp := hlogp p hp
    have h1 : h2 / (2 * √Z * Real.log Z) ≤ h2 / (2 * p * Real.log Z) :=
      div_le_div_of_nonneg_left hh20.le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hlZ.le)
    have h2' := le_trans h1 hQc
    calc h2 / (8 * √Z) = h2 / (2 * √Z * Real.log Z) * (Real.log Z / 4) := by
          field_simp; ring
      _ ≤ ((primesIn (x / p) (h2 / p)).card : ℝ) * Real.log p :=
          mul_le_mul h2' hlp (by positivity) (by positivity)
  have hsumlow : ((primesIn a Ha).card : ℝ) * (h2 / (8 * √Z)) ≤
      shortSum (coeffA δ g Z) x h2 * Real.log Z := by
    refine le_trans ?_ hpair
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hper
  have hfin : δ * h2 / (128 * Real.log Z) ≤ shortSum (coeffA δ g Z) x h2 * Real.log Z := by
    refine le_trans ?_ hsumlow
    calc δ * h2 / (128 * Real.log Z) = δ * √Z / (16 * Real.log Z) * (h2 / (8 * √Z)) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hP' (by positivity)
  rw [le_div_iff₀ hh20]
  have : 1 / 128 * δ / Real.log Z ^ 2 * h2 = δ * h2 / (128 * Real.log Z) / Real.log Z := by
    field_simp
  rw [this, div_le_iff₀ hlZ]
  exact hfin

/-! ## W3 decomposition (PROOF §5–6)

`A(s) = ∑ a_m m^{-s}` is `LSeries (coeffC δ g Z)`; it factors as `P(s) Q(s) / log Z` (fact 3).  The
three analytic inputs are the pointwise bound on `P(1 + it)` (Lemma 4, from Lemma VK), the mean square
of `Q` (Lemma 5, from the MVT), and the mean square of `A` itself (the far tail, from the MVT).
Everything else is bookkeeping. -/

/-- The witness coefficients as complex numbers. -/
noncomputable def coeffC (δ : ℝ) (g : ℝ → ℝ) (Z : ℝ) (m : ℕ) : ℂ := (coeffA δ g Z m : ℂ)

/-- `P(s) = ∑_p (log p) g(p/√Z) p^{-s}` over primes `p ≤ √Z`. -/
noncomputable def primeP (g : ℝ → ℝ) (Z : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (⌊√Z⌋₊ + 1)).filter Nat.Prime,
    ((Real.log p * g (p / √Z) : ℝ) : ℂ) * (p : ℂ) ^ (-s)

/-- `Q(s) = ∑_q q^{-s}` over primes `√Z ≤ q ≤ (1 + 2δ)√Z`. -/
noncomputable def primeQ (δ Z : ℝ) (s : ℂ) : ℂ :=
  ∑ q ∈ (Finset.range (⌊(1 + 2 * δ) * √Z⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ √Z ≤ (q : ℝ)),
    (q : ℂ) ^ (-s)

/-- **W3a.**  The variance in the norm form of `MR16Lemma14`. -/
theorem variance_eq_norm (δ κ : ℝ) (g : ℝ → ℝ) (Z : ℝ) :
    variance δ κ g Z = (1 / paramX δ Z) * ∫ x in (paramX δ Z)..(2 * paramX δ Z),
      ‖shortSumC (coeffC δ g Z) x (paramH1 δ Z) / (paramH1 δ Z : ℂ) -
        shortSumC (coeffC δ g Z) x (paramH2 δ κ Z) / (paramH2 δ κ Z : ℂ)‖ ^ 2 := by
  unfold variance
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hc : ∀ h, shortSumC (coeffC δ g Z) x h = (shortSum (coeffA δ g Z) x h : ℂ) := fun h => by
    simp [shortSumC, shortSum, coeffC]
  simp only [hc]
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- A nonzero term of `coeffA` at `p ∣ m` pins down `m = p q` with `p` the least prime factor. -/
theorem coeffA_term_ne_zero {δ Z : ℝ} (hZ : 1 < Z) {g : ℝ → ℝ} (hg : Admissible δ g) (hδ : 0 < δ)
    {m p : ℕ} (hpm : p ∈ m.primeFactors)
    (h : (if (m / p).Prime ∧ √Z ≤ ((m / p : ℕ) : ℝ) ∧ ((m / p : ℕ) : ℝ) ≤ (1 + 2 * δ) * √Z
      then Real.log p * g (p / √Z) else 0) ≠ 0) :
    (m / p).Prime ∧ √Z ≤ ((m / p : ℕ) : ℝ) ∧ ((m / p : ℕ) : ℝ) ≤ (1 + 2 * δ) * √Z ∧
      (1 - δ / 2) * √Z ≤ p ∧ (p : ℝ) ≤ (1 - δ / 4) * √Z ∧ m = p * (m / p) ∧ m.minFac = p := by
  have hsZ : 0 < √Z := Real.sqrt_pos.2 (by linarith)
  split_ifs at h with hq
  · obtain ⟨hqp, hq1, hq2⟩ := hq
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    obtain ⟨hp1, hp2⟩ := hg.2.2.1 _ (right_ne_zero_of_mul h)
    rw [le_div_iff₀ hsZ] at hp1
    rw [div_le_iff₀ hsZ] at hp2
    have hmpq : m = p * (m / p) := (Nat.mul_div_cancel' hpd).symm
    have hpq : (p : ℝ) < (m / p : ℕ) := by nlinarith
    have hpq' : p < m / p := by exact_mod_cast hpq
    refine ⟨hqp, hq1, hq2, hp1, hp2, hmpq, ?_⟩
    have hm1 : m ≠ 1 := fun h1 => by
      rw [hmpq] at h1; exact hpp.ne_one (Nat.eq_one_of_mul_eq_one_right h1)
    have hmp := Nat.minFac_prime hm1
    have hdvd : m.minFac ∣ p * (m / p) := hmpq ▸ Nat.minFac_dvd m
    rcases (Nat.Prime.dvd_mul hmp).1 hdvd with h' | h'
    · exact (Nat.prime_dvd_prime_iff_eq hmp hpp).1 h'
    · have := (Nat.prime_dvd_prime_iff_eq hmp hqp).1 h'
      have := Nat.minFac_le_of_dvd hpp.two_le hpd
      omega
  · exact absurd rfl h

/-- **W3b (fact 1–2).**  `0 ≤ a_m ≤ 1/2`, and `a_m ≠ 0` forces `X ≤ m < 2X`. -/
theorem coeffA_facts {δ Z : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hZ : 1 < Z) {g : ℝ → ℝ}
    (hg : Admissible δ g) (m : ℕ) :
    0 ≤ coeffA δ g Z m ∧ coeffA δ g Z m ≤ 1 / 2 ∧
      (coeffA δ g Z m ≠ 0 → paramX δ Z ≤ m ∧ (m : ℝ) < 2 * paramX δ Z) := by
  have hsZ : 0 < √Z := Real.sqrt_pos.2 (by linarith)
  have hZsq : √Z * √Z = Z := Real.mul_self_sqrt (by linarith)
  have hlZ : 0 < Real.log Z := Real.log_pos hZ
  set T : ℕ → ℝ := fun p => if (m / p).Prime ∧ √Z ≤ ((m / p : ℕ) : ℝ) ∧
    ((m / p : ℕ) : ℝ) ≤ (1 + 2 * δ) * √Z then Real.log p * g (p / √Z) else 0 with hT
  have hT0 : ∀ p, 0 ≤ T p := fun p => by
    simp only [hT]; split_ifs
    · exact mul_nonneg (Real.log_natCast_nonneg p) (hg.2.1 _).1
    · exact le_rfl
  have hcA : coeffA δ g Z m = (∑ p ∈ m.primeFactors, T p) / Real.log Z := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hcA]; exact div_nonneg (Finset.sum_nonneg fun p _ => hT0 p) hlZ.le
  · rw [hcA, div_le_iff₀ hlZ]
    by_cases hm2 : m < 2
    · have : ∀ p, T p = 0 := fun p => by
        simp only [hT]
        rw [ite_eq_right]
        rintro ⟨hq, -⟩
        have : m / p ≤ 1 := (Nat.div_le_self m p).trans (by omega)
        have := hq.two_le; omega
      rw [Finset.sum_eq_zero fun p _ => this p]; positivity
    have hmem : m.minFac ∈ m.primeFactors :=
      Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩
    rw [Finset.sum_eq_single m.minFac]
    · by_cases h0 : T m.minFac = 0
      · rw [h0]; positivity
      · obtain ⟨-, -, -, -, hp2, -, -⟩ := coeffA_term_ne_zero hZ hg hδ hmem h0
        have hp0 : (0 : ℝ) < m.minFac := by
          have : 0 < m.minFac := (Nat.prime_of_mem_primeFactors hmem).pos
          exact_mod_cast this
        have hle : Real.log m.minFac ≤ Real.log Z / 2 := by
          rw [← Real.log_sqrt (by linarith)]
          exact Real.log_le_log hp0 (hp2.trans (by nlinarith))
        have : T m.minFac ≤ Real.log m.minFac := by
          simp only [hT]; split_ifs
          · have := (hg.2.1 (m.minFac / √Z)).2
            have := Real.log_natCast_nonneg m.minFac
            nlinarith
          · exact Real.log_natCast_nonneg _
        linarith
    · intro p hpm hne
      by_contra h0
      exact hne (coeffA_term_ne_zero hZ hg hδ hpm h0).2.2.2.2.2.2.symm
    · intro h; exact absurd hmem h
  · intro hne
    rw [hcA] at hne
    obtain ⟨p, hpm, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.1 hne).1
    obtain ⟨-, hq1, hq2, hp1, hp2, hmpq, -⟩ := coeffA_term_ne_zero hZ hg hδ hpm hp
    have hm : (m : ℝ) = p * ((m / p : ℕ) : ℝ) := by exact_mod_cast hmpq
    unfold paramX
    constructor
    · have : (1 - δ / 2) * Z = (1 - δ / 2) * √Z * √Z := by rw [mul_assoc, hZsq]
      rw [this, hm]
      exact mul_le_mul hp1 hq1 hsZ.le (by positivity)
    · have h1 : (m : ℝ) ≤ (1 - δ / 4) * √Z * ((1 + 2 * δ) * √Z) := by
        rw [hm]; exact mul_le_mul hp2 hq2 (by positivity) (by nlinarith)
      have : (1 - δ / 4) * √Z * ((1 + 2 * δ) * √Z) = (1 - δ / 4) * (1 + 2 * δ) * Z := by
        linear_combination (1 - δ / 4) * (1 + 2 * δ) * hZsq
      rw [this] at h1
      have : 0 < Z := by linarith
      nlinarith

/-- The `p`-range of `P`. -/
noncomputable def setP (Z : ℝ) : Finset ℕ := (Finset.range (⌊√Z⌋₊ + 1)).filter Nat.Prime

/-- The `q`-range of `Q`. -/
noncomputable def setQ (δ Z : ℝ) : Finset ℕ :=
  (Finset.range (⌊(1 + 2 * δ) * √Z⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ √Z ≤ (q : ℝ))

theorem mem_setQ {δ Z : ℝ} (hδ : 0 < δ) {q : ℕ} :
    q ∈ setQ δ Z ↔ q.Prime ∧ √Z ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 + 2 * δ) * √Z := by
  rw [setQ, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h3, ?_⟩
    have : 0 ≤ (1 + 2 * δ) * √Z := by positivity
    exact (Nat.le_floor_iff this).1 h1
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Nat.le_floor h3, h1, h2⟩

/-- `a_m log Z = ∑_{p ∈ P-range} [p ∣ m, m/p ∈ Q-range] (log p) g(p/√Z)`. -/
theorem coeffA_mul_log_eq {δ Z : ℝ} (hδ : 0 < δ) (hZ : 1 < Z) {g : ℝ → ℝ} (hg : Admissible δ g)
    (m : ℕ) :
    coeffA δ g Z m * Real.log Z = ∑ p ∈ setP Z,
      (if p ∣ m ∧ m / p ∈ setQ δ Z then Real.log p * g (p / √Z) else 0) := by
  have hlZ : 0 < Real.log Z := Real.log_pos hZ
  have hsZ : 0 < √Z := Real.sqrt_pos.2 (by linarith)
  rw [coeffA, div_mul_cancel₀ _ hlZ.ne']
  refine Finset.sum_bij_ne_zero (fun p _ _ => p) ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
  · intro p hpm hne
    obtain ⟨-, -, -, -, hp2, -, -⟩ := coeffA_term_ne_zero hZ hg hδ hpm hne
    rw [setP, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨Nat.le_floor (hp2.trans (by nlinarith)), Nat.prime_of_mem_primeFactors hpm⟩
  · intro p hp hne
    split_ifs at hne with hc
    · obtain ⟨hpd, hq⟩ := hc
      obtain ⟨hqp, -, -⟩ := (mem_setQ hδ).1 hq
      have hpp : p.Prime := (Finset.mem_filter.1 hp).2
      have hm0 : m ≠ 0 := by
        rintro rfl; rw [Nat.zero_div] at hqp; exact Nat.not_prime_zero hqp
      exact ⟨p, Nat.mem_primeFactors.2 ⟨hpp, hpd, hm0⟩, by
        rw [ite_eq_left ((mem_setQ hδ).1 hq)]; exact hne, rfl⟩
    · exact absurd rfl hne
  · intro p hpm hne
    have h := coeffA_term_ne_zero hZ hg hδ hpm hne
    rw [ite_eq_left ⟨h.1, h.2.1, h.2.2.1⟩, ite_eq_left ⟨Nat.dvd_of_mem_primeFactors hpm,
      (mem_setQ hδ).2 ⟨h.1, h.2.1, h.2.2.1⟩⟩]

/-- **W3c (fact 3).**  `A(s) = P(s) Q(s) / log Z`. -/
theorem LSeries_coeffC_eq {δ Z : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hZ : 1 < Z) {g : ℝ → ℝ}
    (hg : Admissible δ g) (s : ℂ) :
    LSeries (coeffC δ g Z) s = primeP g Z s * primeQ δ Z s / (Real.log Z : ℂ) := by
  classical
  have hlZ : (Real.log Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hZ).ne'
  set w : ℕ → ℂ := fun p => ((Real.log p * g (p / √Z) : ℝ) : ℂ) with hw
  set f : ℕ → ℕ → ℂ := fun p m =>
    (if p ∣ m ∧ m / p ∈ setQ δ Z then w p else 0) * (m : ℂ) ^ (-s) with hf
  have hc0 : coeffC δ g Z 0 = 0 := by simp [coeffC, coeffA]
  have hterm : ∀ m, LSeries.term (coeffC δ g Z) s m = (∑ p ∈ setP Z, f p m) / (Real.log Z : ℂ) := by
    intro m
    rw [LSeries.term_def₀ hc0, coeffC]
    have h := coeffA_mul_log_eq hδ hZ hg m
    have : (coeffA δ g Z m : ℂ) = (∑ p ∈ setP Z,
        (if p ∣ m ∧ m / p ∈ setQ δ Z then w p else 0)) / (Real.log Z : ℂ) := by
      rw [eq_div_iff hlZ]
      have := congrArg (fun r : ℝ => (r : ℂ)) h
      simp only [Complex.ofReal_mul, Complex.ofReal_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [hw]
    rw [this, div_mul_eq_mul_div, Finset.sum_mul]
  -- each `f p` is supported on `p · Q`
  have hsupp : ∀ p ∈ setP Z, ∀ m ∉ (setQ δ Z).image (fun q => p * q), f p m = 0 := by
    intro p _ m hm
    simp only [hf]
    rw [ite_eq_right, zero_mul]
    rintro ⟨hpd, hq⟩
    exact hm (Finset.mem_image.2 ⟨m / p, hq, Nat.mul_div_cancel' hpd⟩)
  have hsum1 : ∀ p ∈ setP Z, Summable (f p) := fun p hp =>
    summable_of_ne_finset_zero (hsupp p hp)
  have hfp : ∀ p ∈ setP Z, ∑' m, f p m = ∑ q ∈ setQ δ Z, w p * (p : ℂ) ^ (-s) * (q : ℂ) ^ (-s) := by
    intro p hp
    have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.pos
    rw [tsum_eq_sum (hsupp p hp), Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [hf]
    rw [ite_eq_left ⟨dvd_mul_right p q, by rw [Nat.mul_div_cancel_left q hp0]; exact hq⟩]
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]; ring
  rw [LSeries, tsum_congr hterm, tsum_div_const, Summable.tsum_finsetSum hsum1,
    Finset.sum_congr rfl hfp, primeP, primeQ, Finset.sum_mul_sum]
  rfl

/-- **W3d, Mellin decay.**  For `f` of class `C¹` vanishing off `(a, b) ⊂ (0, ∞)`,
`|t| · |mellin f (1 − it)|` is bounded: one integration by parts against `x^{1−it}`. -/
theorem mellin_one_sub_mul_I_decay {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hs : ∀ x, f x ≠ 0 → a < x ∧ x < b) :
    ∃ K : ℝ, ∀ t : ℝ, ‖mellin f (1 - t * I)‖ * |t| ≤ K := by
  have hfa : f a = 0 := by by_contra h; exact lt_irrefl _ (hs a h).1
  have hfb : f b = 0 := by by_contra h; exact lt_irrefl _ (hs b h).2
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hdc.norm.continuousOn)
  refine ⟨(b - a) * (|M| * b), fun t => ?_⟩
  set s : ℂ := 1 - t * I with hsdef
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hsdef] at this
  have hab' : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  -- the Mellin integral is an integral over `[a, b]`
  have hmel : mellin f s = ∫ x in a..b, f x * (s * (x : ℂ) ^ (s - 1)) / s := by
    rw [mellin, intervalIntegral.integral_of_le hab,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc a b) measurableSet_Ioi
      (fun x hx => Set.mem_Ioi.mpr (show (0 : ℝ) < x by linarith [hx.1]))]
    · refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      rw [smul_eq_mul]; field_simp
    · intro x hx
      have : f x = 0 := by
        by_contra h; exact hx.2 ⟨(hs x h).1, (hs x h).2.le⟩
      simp [this]
  have hibp : ∫ x in a..b, f x * (s * (x : ℂ) ^ (s - 1)) =
      f b * (b : ℂ) ^ s - f a * (a : ℂ) ^ s - ∫ x in a..b, deriv f x * (x : ℂ) ^ s := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
    · intro x _
      exact (hf.differentiable one_ne_zero x).hasDerivAt
    · intro x hx
      rw [hab'] at hx
      exact hasDerivAt_ofReal_cpow_const (ne_of_gt (by linarith [hx.1])) hs0
    · exact hdc.intervalIntegrable _ _
    · apply ContinuousOn.intervalIntegrable
      rw [hab']
      intro x hx
      apply ContinuousAt.continuousWithinAt
      exact continuousAt_const.mul (continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1])))
  have hkey : mellin f s * s = -∫ x in a..b, deriv f x * (x : ℂ) ^ s := by
    rw [hmel, intervalIntegral.integral_div, div_mul_cancel₀ _ hs0, hibp, hfa, hfb]; ring
  have hts : |t| ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s; simpa [hsdef] using this
  have hbound : ‖∫ x in a..b, deriv f x * (x : ℂ) ^ s‖ ≤ |M| * b * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : s.re = 1 := by simp [hsdef]
    rw [hre, Real.rpow_one]
    exact mul_le_mul ((by simpa using hM x ⟨hx.1.le, hx.2⟩ : ‖deriv f x‖ ≤ M).trans (le_abs_self M)) hx.2 hx0.le (abs_nonneg _)
  calc ‖mellin f s‖ * |t| ≤ ‖mellin f s‖ * ‖s‖ := mul_le_mul_of_nonneg_left hts (norm_nonneg _)
    _ = ‖mellin f s * s‖ := (norm_mul _ _).symm
    _ ≤ |M| * b * |b - a| := by rw [hkey, norm_neg]; exact hbound
    _ = (b - a) * (|M| * b) := by rw [abs_of_nonneg (sub_nonneg.2 hab)]; ring

/-- The cutoff `g₀(u) = g(u)/u` that turns `P(1 + it)` into a Lemma-VK sum. -/
noncomputable def cutoffDiv (g : ℝ → ℝ) : ℝ → ℂ := fun u => ((g u / u : ℝ) : ℂ)

theorem cutoffDiv_facts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) {g : ℝ → ℝ} (hg : Admissible δ g) :
    (∀ k : ℕ, ContDiff ℝ k (cutoffDiv g)) ∧ HasCompactSupport (cutoffDiv g) ∧
      tsupport (cutoffDiv g) ⊆ Set.Ioi 0 ∧ (∀ u, cutoffDiv g u ≠ 0 → 1 / 2 < u ∧ u < 1) ∧
      ∀ u, ‖cutoffDiv g u‖ ≤ 2 := by
  obtain ⟨hs, hb, hsupp, -⟩ := hg
  have hz : ∀ u, cutoffDiv g u ≠ 0 → 1 - δ / 2 ≤ u ∧ u ≤ 1 - δ / 4 := by
    intro u hu
    apply hsupp
    intro h0; apply hu; simp [cutoffDiv, h0]
  have hsub : Function.support (cutoffDiv g) ⊆ Set.Icc (1 - δ / 2) (1 - δ / 4) :=
    fun u hu => hz u hu
  have hts : tsupport (cutoffDiv g) ⊆ Set.Icc (1 - δ / 2) (1 - δ / 4) :=
    closure_minimal hsub isClosed_Icc
  refine ⟨fun k => ?_, HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1 - δ / 2) (b := 1 - δ / 4)) hsub, ?_, ?_, ?_⟩
  · have hr : ContDiff ℝ k (fun u => g u / u) := by
      rw [contDiff_iff_contDiffAt]
      intro u
      rcases eq_or_ne u 0 with rfl | hu
      · apply contDiffAt_const (c := (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)] with v hv
        by_contra h
        have h1 : g v ≠ 0 := fun h0 => h (by simp [h0])
        have := (hsupp v h1).1; simp at hv; linarith
      · exact ((hs k).contDiffAt).div contDiffAt_id hu
    exact Complex.ofRealCLM.contDiff.comp hr

  · exact hts.trans fun u hu => show (0:ℝ) < u by linarith [hu.1]
  · intro u hu
    have := hz u hu; constructor <;> linarith [this.1, this.2]
  · intro u
    by_cases hu : cutoffDiv g u = 0
    · rw [hu, norm_zero]; norm_num
    · have h1 := hz u hu
      have hu0 : 1 / 2 < u := by linarith [h1.1]
      simp only [cutoffDiv, Complex.norm_real, Real.norm_eq_abs, abs_div]
      rw [abs_of_nonneg (hb u).1, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
      linarith [(hb u).2]

/-- **W3d, decomposition.**  `√Z · P(1 + it)` is the Lemma-VK sum for `g₀ = cutoffDiv g` at
`P = √Z`, up to the prime powers, which cost at most `2(ψ − θ)(√Z)`. -/
theorem primeP_decomp {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) {g : ℝ → ℝ} (hg : Admissible δ g)
    {Z : ℝ} (hZ : 1 ≤ Z) (t : ℝ) :
    ‖(√Z : ℂ) * primeP g Z (1 + t * I) - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (n : ℂ) ^ (-((t : ℂ) * I)) * cutoffDiv g (n / √Z)‖ ≤ 2 * (ψ √Z - θ √Z) := by
  classical
  obtain ⟨-, -, -, hsupp, hbd⟩ := cutoffDiv_facts hδ hδ' hg
  set P := √Z with hP
  have hP1 : 1 ≤ P := Real.one_le_sqrt.2 hZ
  set N := ⌊P⌋₊ with hN
  set F : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (n : ℂ) ^ (-((t : ℂ) * I)) * cutoffDiv g (n / P) with hF
  have htsum : ∑' n, F n = ∑ n ∈ Finset.Ioc 0 N, F n := by
    apply tsum_eq_sum
    intro n hn
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with hn | hn
    · simp [hF, Nat.le_zero.1 hn]
    · have : cutoffDiv g (n / P) = 0 := by
        by_contra h
        have h1 := (hsupp _ h).2
        rw [div_lt_one (by linarith)] at h1
        have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
        linarith [Nat.lt_floor_add_one P]
      simp [hF, this]
  rw [htsum, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 N) Nat.Prime]
  have hprime : (P : ℂ) * primeP g Z (1 + t * I) = ∑ n ∈ (Finset.Ioc 0 N).filter Nat.Prime, F n := by
    rw [primeP, Finset.mul_sum, ← hP, ← hN]
    have hset : (Finset.range (N + 1)).filter Nat.Prime = (Finset.Ioc 0 N).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < P).ne'
    simp only [hF, cutoffDiv, ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [show -(1 + (t : ℂ) * I) = -1 + -((t : ℂ) * I) by ring, Complex.cpow_add _ _ hpc,
      Complex.cpow_neg_one]
    push_cast
    field_simp
  rw [← hprime, sub_add_cancel_left, norm_neg]
  calc ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Prime), F n‖
      ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ n.Prime), 2 * ArithmeticFunction.vonMangoldt n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hn0 : 0 < n := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1).1
        simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_natCast_cpow_of_pos hn0]
        simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          neg_zero, Real.rpow_zero, mul_one]
        nlinarith [hbd (n / P), ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    _ = 2 * (ψ P - θ P) := by
        rw [← Finset.mul_sum, Chebyshev.psi, Chebyshev.theta,
          ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊P⌋₊) Nat.Prime]
        congr 1
        have : ∑ x ∈ Finset.Ioc 0 ⌊P⌋₊ with Nat.Prime x, ArithmeticFunction.vonMangoldt x =
            ∑ p ∈ Finset.Ioc 0 ⌊P⌋₊ with Nat.Prime p, Real.log ↑p :=
          Finset.sum_congr rfl fun p hp =>
            ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2
        rw [this]; ring

/-- W3d asymptotics in `L = log Z`. -/
theorem primeP_small_logFacts : ∀ᶠ L : ℝ in atTop, 3 ≤ L ∧ 8 * L ^ ((1:ℝ)/10) ≤ L ^ ((1:ℝ)/6) ∧
    2 * L * Real.exp (-(L ^ ((1:ℝ)/6) / 8)) ≤ 1 := by
  have h1 : ∀ᶠ L : ℝ in atTop, 8 ≤ L ^ ((1:ℝ)/15) :=
    (tendsto_rpow_atTop (by norm_num)).eventually (eventually_ge_atTop 8)
  have h2 : Tendsto (fun L : ℝ => (L ^ ((1:ℝ)/6)) ^ (6:ℝ) * Real.exp (-(1/8) * L ^ ((1:ℝ)/6)))
      atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 (1/8) (by norm_num)).comp
      (tendsto_rpow_atTop (by norm_num))
  have h2' := h2.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [h1, h2', eventually_ge_atTop (3:ℝ)] with L hL1 hL2 hL3
  have hL0 : 0 ≤ L := by linarith
  refine ⟨hL3, ?_, ?_⟩
  · have : L ^ ((1:ℝ)/6) = L ^ ((1:ℝ)/15) * L ^ ((1:ℝ)/10) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [this]; exact mul_le_mul_of_nonneg_right hL1 (by positivity)
  · have : (L ^ ((1:ℝ)/6)) ^ (6:ℝ) = L := by
      rw [← Real.rpow_mul hL0]; norm_num
    rw [this] at hL2
    have : -(1/8) * L ^ ((1:ℝ)/6) = -(L ^ ((1:ℝ)/6) / 8) := by ring
    rw [this] at hL2
    linarith

/-- **W3d, parameters.**  With `P = √Z`, `T = 16Z`, `ε = 1/6`: the VK error, `1/P`, and the
prime-power error are all `≤ 1/T₀` after scaling. -/
theorem primeP_small_params {κ : ℝ} (_hκ : 0 < κ) (hκ' : κ ≤ 1) : ∀ᶠ Z : ℝ in atTop, 16 ≤ Z ∧
    Real.exp (-(Real.log √Z / Real.log (16 * Z) ^ ((2:ℝ)/3 + 1/6))) * Real.log (16 * Z) *
      paramT0 κ Z ≤ 1 ∧ paramT0 κ Z ≤ √Z ∧ 2 * (2 * √(√Z) * Real.log √Z) * paramT0 κ Z ≤ √Z := by
  filter_upwards [Real.tendsto_log_atTop.eventually primeP_small_logFacts,
    eventually_gt_atTop (0:ℝ)] with Z ⟨hL3, h8, hexp⟩ hZ0
  set L := Real.log Z with hL
  have hZ : Z = Real.exp L := (Real.exp_log hZ0).symm
  have hL0 : 0 ≤ L := by linarith
  have hsq : √Z = Real.exp (L / 2) := by
    rw [hZ, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
  have hsq2 : √(√Z) = Real.exp (L / 4) := by
    rw [hsq, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
  have hlsq : Real.log √Z = L / 2 := by rw [hsq, Real.log_exp]
  have hl16 : Real.log 16 < 3 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  have hl16' : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlog16 : Real.log (16 * Z) = Real.log 16 + L := Real.log_mul (by norm_num) hZ0.ne'
  have h16 : 16 ≤ Z := by
    rw [hZ]; have := Real.add_one_le_exp L
    have h3 : Real.exp 3 ≤ Real.exp L := Real.exp_le_exp.2 hL3
    have : (16:ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; nlinarith
    linarith
  have hT0 : paramT0 κ Z ≤ Real.exp (L ^ ((1:ℝ)/10)) := by
    rw [paramT0, ← hL]; apply Real.exp_le_exp.2
    have : 0 ≤ L ^ ((1:ℝ)/10) := by positivity
    nlinarith
  have h16le : L ^ ((1:ℝ)/6) ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L by linarith) (show (1:ℝ)/6 ≤ 1 by norm_num)
    simpa using this
  have hkey : L ^ ((1:ℝ)/10) - L / 4 ≤ -(L ^ ((1:ℝ)/6) / 8) := by linarith
  have hT0pos : 0 < paramT0 κ Z := by rw [paramT0]; positivity
  refine ⟨h16, ?_, ?_, ?_⟩
  · -- (A)
    have hlo : L ≤ Real.log (16 * Z) := by rw [hlog16]; linarith
    have hhi : Real.log (16 * Z) ≤ 2 * L := by rw [hlog16]; linarith
    have hpow : Real.log (16 * Z) ^ ((2:ℝ)/3 + 1/6) ≤ 2 * L ^ ((5:ℝ)/6) := by
      calc Real.log (16 * Z) ^ ((2:ℝ)/3 + 1/6) ≤ (2 * L) ^ ((5:ℝ)/6) := by
            norm_num; exact Real.rpow_le_rpow (by linarith) hhi (by norm_num)
        _ = 2 ^ ((5:ℝ)/6) * L ^ ((5:ℝ)/6) := Real.mul_rpow (by norm_num) hL0
        _ ≤ 2 * L ^ ((5:ℝ)/6) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
              (show (5:ℝ)/6 ≤ 1 by norm_num)
            simpa using this
    have hL56 : 0 < L ^ ((5:ℝ)/6) := by positivity
    have hsplit : L = L ^ ((1:ℝ)/6) * L ^ ((5:ℝ)/6) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hratio : L ^ ((1:ℝ)/6) / 4 ≤ Real.log √Z / Real.log (16 * Z) ^ ((2:ℝ)/3 + 1/6) := by
      rw [hlsq, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      calc L ^ ((1:ℝ)/6) / 4 * Real.log (16 * Z) ^ ((2:ℝ)/3 + 1/6)
          ≤ L ^ ((1:ℝ)/6) / 4 * (2 * L ^ ((5:ℝ)/6)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = L / 2 := by nth_rewrite 3 [hsplit]; ring
    calc Real.exp (-(Real.log √Z / Real.log (16 * Z) ^ ((2:ℝ)/3 + 1/6))) * Real.log (16 * Z) *
          paramT0 κ Z ≤ Real.exp (-(L ^ ((1:ℝ)/6) / 4)) * (2 * L) * Real.exp (L ^ ((1:ℝ)/10)) := by
          apply mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (by linarith)) hhi (by linarith)
            (by positivity)) hT0 hT0pos.le (by positivity)
      _ = 2 * L * Real.exp (-(L ^ ((1:ℝ)/6) / 4) + L ^ ((1:ℝ)/10)) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 * L * Real.exp (-(L ^ ((1:ℝ)/6) / 8)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
      _ ≤ 1 := hexp
  · rw [hsq]; exact hT0.trans (Real.exp_le_exp.2 (by linarith))
  · rw [hsq2, hlsq, hsq]
    calc 2 * (2 * Real.exp (L / 4) * (L / 2)) * paramT0 κ Z
        ≤ 2 * (2 * Real.exp (L / 4) * (L / 2)) * Real.exp (L ^ ((1:ℝ)/10)) :=
          mul_le_mul_of_nonneg_left hT0 (by positivity)
      _ = (2 * L * Real.exp (L ^ ((1:ℝ)/10) - L / 4)) * Real.exp (L / 2) := by
          rw [Real.exp_sub, show L / 2 = L / 4 + L / 4 by ring, Real.exp_add]; field_simp; ring
      _ ≤ (2 * L * Real.exp (-(L ^ ((1:ℝ)/6) / 8))) * Real.exp (L / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hkey) (by positivity)
      _ ≤ Real.exp (L / 2) := by
          have := Real.exp_pos (L / 2); nlinarith

/-- **W3d (Lemma 4).**  `|P(1 + it)| ≪ 1/T₀` for `T₀ ≤ |t| ≤ 8X`: the Mellin main term decays like
`1/|t|`, the VK error and the prime powers are smaller.  Confidence 90% (PROOF Lemma 4). -/
theorem primeP_small (hVK : SmoothPrimeSumVK) {δ κ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) {g : ℝ → ℝ} (hg : Admissible δ g) :
    ∃ K : ℝ, ∀ᶠ Z : ℝ in atTop, ∀ t : ℝ, paramT0 κ Z ≤ |t| → |t| ≤ 8 * paramX δ Z →
      ‖primeP g Z (1 + t * I)‖ ≤ K / paramT0 κ Z := by
  obtain ⟨hs, hc, ht, hsupp, -⟩ := cutoffDiv_facts hδ hδ' hg
  obtain ⟨Km, hKm⟩ := mellin_one_sub_mul_I_decay (f := cutoffDiv g) (by exact_mod_cast hs 1)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) hsupp
  obtain ⟨C, hC⟩ := hVK (cutoffDiv g) hs hc ht (1/6) (by norm_num)
  refine ⟨Km + 2 * |C| + 1, ?_⟩
  filter_upwards [primeP_small_params hκ hκ'] with Z ⟨h16, hA, hB, hCc⟩ t ht0 htX
  set T0 := paramT0 κ Z with hT0
  set P := √Z with hP
  have hT0pos : 0 < T0 := by rw [hT0, paramT0]; positivity
  have hP4 : 4 ≤ P := by
    rw [hP, show (4:ℝ) = √16 by rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h16
  have hPZ : P ≤ 16 * Z := by
    have : P ≤ P * P := by nlinarith
    rw [hP, Real.mul_self_sqrt (by linarith)] at this; linarith
  have hX : paramX δ Z ≤ Z := by rw [paramX]; nlinarith
  have htT : |t| ≤ 16 * Z / 2 := by linarith
  have hVKt := hC P (16 * Z) t (by linarith) (by linarith) hPZ htT
  set e := Real.exp (-(Real.log P / Real.log (16 * Z) ^ ((2:ℝ)/3 + 1/6))) with he
  set S := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-((t : ℂ) * I)) *
    cutoffDiv g (n / P)
  set M := mellin (cutoffDiv g) (1 - t * I)
  have hdec := primeP_decomp hδ hδ' hg (by linarith : (1:ℝ) ≤ Z) t
  have hpsi : ψ P - θ P ≤ 2 * √P * Real.log P := Chebyshev.psi_sub_theta_le (by linarith)
  have hW : ‖M * (P : ℂ) ^ (1 - t * I)‖ = ‖M‖ * P := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp
  have hMb : ‖M‖ * T0 ≤ Km := by
    have := hKm t
    exact (mul_le_mul_of_nonneg_left ht0 (norm_nonneg _)).trans this
  have htot : P * ‖primeP g Z (1 + t * I)‖ ≤
      2 * (2 * √P * Real.log P) + |C| * (P * e * Real.log (16 * Z) + 1) + ‖M‖ * P := by
    have h1 : P * ‖primeP g Z (1 + t * I)‖ = ‖(P : ℂ) * primeP g Z (1 + t * I)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [h1]
    have hE0 : 0 ≤ P * e * Real.log (16 * Z) + 1 := by
      have : 0 ≤ Real.log (16 * Z) := Real.log_nonneg (by linarith)
      positivity
    calc ‖(P : ℂ) * primeP g Z (1 + t * I)‖
        ≤ ‖(P : ℂ) * primeP g Z (1 + t * I) - S‖ + ‖S - M * (P : ℂ) ^ (1 - t * I)‖ +
            ‖M * (P : ℂ) ^ (1 - t * I)‖ := by
          have := norm_add₃_le (a := (P : ℂ) * primeP g Z (1 + t * I) - S)
            (b := S - M * (P : ℂ) ^ (1 - t * I)) (c := M * (P : ℂ) ^ (1 - t * I))
          simpa using this
      _ ≤ 2 * (2 * √P * Real.log P) + |C| * (P * e * Real.log (16 * Z) + 1) + ‖M‖ * P := by
          rw [hW]
          gcongr
          · exact hdec.trans (by linarith)
          · exact hVKt.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hE0)
  rw [le_div_iff₀ hT0pos]
  have hP0 : 0 < P := by linarith
  -- multiply `htot` by `T0` and compare termwise with `P * K`
  have key : P * (‖primeP g Z (1 + t * I)‖ * T0) ≤ P * (Km + 2 * |C| + 1) := by
    have hCabs : 0 ≤ |C| := abs_nonneg C
    have e1 : 2 * (2 * √P * Real.log P) * T0 ≤ P := hCc
    have e2 : |C| * (P * e * Real.log (16 * Z)) * T0 ≤ |C| * P := by
      have : e * Real.log (16 * Z) * T0 ≤ 1 := hA
      rw [show |C| * (P * e * Real.log (16 * Z)) * T0 = |C| * P * (e * Real.log (16 * Z) * T0) by ring]
      exact mul_le_of_le_one_right (by positivity) this
    have e3 : |C| * T0 ≤ |C| * P := mul_le_mul_of_nonneg_left hB hCabs
    have e4 : ‖M‖ * P * T0 ≤ Km * P := by nlinarith
    have := mul_le_mul_of_nonneg_right htot hT0pos.le
    nlinarith
  exact le_of_mul_le_mul_left key hP0

/-- **W3e (Lemma 5).**  `∫_{-U}^{U} |Q(1 + it)|² dt ≪ (U + √Z)/√Z`, from the MVT with `a_q = 1/q`
and `∑ q^{-2} ≤ 1/√Z`.  (The PROOF's extra `1/log Z` is not needed.) -/
theorem primeQ_meanSquare (hMVT : MontgomeryVaughanMVT) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ K : ℝ, ∀ᶠ Z : ℝ in atTop, ∀ U : ℝ, 1 ≤ U →
      ∫ t in (-U)..U, ‖primeQ δ Z (1 + t * I)‖ ^ 2 ≤ K * (U + √Z) / √Z := by
  obtain ⟨C, hC⟩ := hMVT
  refine ⟨12 * |C|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ U hU
  classical
  set N : ℕ := ⌊(1 + 2 * δ) * √Z⌋₊ with hN
  have hsZ : 1 ≤ √Z := Real.one_le_sqrt.2 hZ
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; nlinarith)
  have hNle : (N : ℝ) ≤ 3 * √Z := (Nat.floor_le (by positivity)).trans (by nlinarith)
  set a : ℕ → ℂ := fun n => if n ∈ setQ δ Z then ((n : ℂ))⁻¹ else 0 with ha
  have hsupp : ∀ n, (n = 0 ∨ N < n) → a n = 0 := by
    intro n hn
    simp only [ha]
    rw [ite_eq_right]
    intro hq
    have := (mem_setQ hδ).1 hq
    rcases hn with rfl | hn
    · exact Nat.not_prime_zero this.1
    · have : (n : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast Nat.le_floor this.2.2
      exact absurd (by exact_mod_cast this : n ≤ N) (by omega)
  have hQ : ∀ t : ℝ, primeQ δ Z (1 + t * I) =
      ∑ n ∈ Finset.range (N + 1), a n * (n : ℂ) ^ (-((t : ℂ) * I)) := by
    intro t
    rw [primeQ]
    have hsub : (Finset.range (N + 1)).filter (fun q : ℕ => q.Prime ∧ √Z ≤ (q : ℝ)) = setQ δ Z := rfl
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (· ∈ setQ δ Z)]
    rw [Finset.sum_eq_zero (s := (Finset.range (N + 1)).filter (fun n => n ∉ setQ δ Z))
      (fun n hn => by simp only [ha]; rw [ite_eq_right (Finset.mem_filter.1 hn).2, zero_mul]), add_zero]
    have : (Finset.range (N + 1)).filter (· ∈ setQ δ Z) = setQ δ Z := by
      ext n; simp only [Finset.mem_filter]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(Finset.mem_filter.1 h).1, h⟩
    rw [this]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [ha]; rw [ite_eq_left hn]
    have hn0 : (n : ℂ) ≠ 0 := by
      have := ((mem_setQ hδ).1 hn).1.pos; exact_mod_cast this.ne'
    rw [show -(1 + (t : ℂ) * I) = -1 + -((t : ℂ) * I) by ring,
      Complex.cpow_add _ _ hn0, Complex.cpow_neg_one]
  have hsq : ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 ≤ (N + 1) / Z := by
    calc ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 ≤ ∑ _n ∈ Finset.range (N + 1), 1 / Z := by
          refine Finset.sum_le_sum fun n _ => ?_
          simp only [ha]
          split_ifs with hn
          · obtain ⟨-, h2, -⟩ := (mem_setQ hδ).1 hn
            rw [norm_inv, Complex.norm_natCast, inv_pow, ← one_div]
            apply one_div_le_one_div_of_le (by positivity)
            have := mul_le_mul h2 h2 (by positivity) (by positivity)
            rw [Real.mul_self_sqrt (by linarith)] at this; nlinarith
          · simp; positivity
      _ = (N + 1) / Z := by simp; ring
  have hint := hC N U a hN1 (by linarith) hsupp
  simp_rw [hQ]
  refine hint.trans ?_
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by positivity
  have hZpos : 0 < Z := by linarith
  have hZ' : Z = √Z * √Z := (Real.mul_self_sqrt hZpos.le).symm
  calc C * (U + N) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2
      ≤ |C| * (U + N) * ((N + 1) / Z) := by
        have h0 : 0 ≤ U + N := by positivity
        calc C * (U + N) * _ ≤ |C| * (U + N) * _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h0) hsum0
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ |C| * (3 * (U + √Z)) * (4 * √Z / Z) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
          (div_le_div_of_nonneg_right (by nlinarith) hZpos.le) (by positivity) (by positivity)
    _ = 12 * |C| * (U + √Z) / √Z := by
        have h4 : 4 * √Z / Z = 4 / √Z := by
          rw [div_eq_div_iff hZpos.ne' (by positivity)]; linear_combination -4 * hZ'
        rw [h4]; field_simp; ring

/-- **W3f (the far tail).**  `∫_{-T}^{T} |A(1 + it)|² dt ≪ (T + Z)/Z`, from the MVT with
`|a_m/m| ≤ 1/X` on `[X, 2X)`. -/
theorem coeffC_meanSquare (hMVT : MontgomeryVaughanMVT) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    {g : ℝ → ℝ} (hg : Admissible δ g) :
    ∃ K : ℝ, ∀ᶠ Z : ℝ in atTop, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (-T)..T, ‖LSeries (coeffC δ g Z) (1 + t * I)‖ ^ 2 ≤ K * (T + Z) / Z := by
  obtain ⟨C, hC⟩ := hMVT
  refine ⟨2 * |C|, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with Z hZ T hT
  classical
  have hZ1 : 1 < Z := by linarith
  set X := paramX δ Z with hX
  have hXlo : 7 / 8 * Z ≤ X := by rw [hX, paramX]; nlinarith
  have hXhi : X ≤ Z := by rw [hX, paramX]; nlinarith
  set N : ℕ := ⌊2 * X⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNle : (N : ℝ) ≤ 2 * Z := (Nat.floor_le (by linarith)).trans (by linarith)
  set a : ℕ → ℂ := fun n => coeffC δ g Z n * ((n : ℂ))⁻¹ with ha
  have hfacts := coeffA_facts hδ hδ' hZ1 hg
  have hc0 : ∀ n, (n = 0 ∨ N < n) → coeffA δ g Z n = 0 := by
    intro n hn
    by_contra h
    obtain ⟨h1, h2⟩ := (hfacts n).2.2 h
    rcases hn with rfl | hn
    · push_cast at h1; linarith
    · have : n ≤ N := Nat.le_floor h2.le
      omega
  have hsupp : ∀ n, (n = 0 ∨ N < n) → a n = 0 := by
    intro n hn; simp [ha, coeffC, hc0 n hn]
  have hL : ∀ t : ℝ, LSeries (coeffC δ g Z) (1 + t * I) =
      ∑ n ∈ Finset.range (N + 1), a n * (n : ℂ) ^ (-((t : ℂ) * I)) := by
    intro t
    rw [LSeries, tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hsupp 0 (Or.inl rfl)]
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [LSeries.term_of_ne_zero hn.ne', ha]
        simp only
        rw [show (1 + (t : ℂ) * I) = 1 + -(-((t : ℂ) * I)) by ring,
          Complex.cpow_add _ _ hn0, Complex.cpow_one, Complex.cpow_neg]
        field_simp
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have : coeffC δ g Z n = 0 := by simp [coeffC, hc0 n (Or.inr (by omega))]
      simp [LSeries.term, this]
  have hsq : ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 ≤ 1 / Z := by
    calc ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2
        ≤ ∑ _n ∈ Finset.range (N + 1), 1 / (4 * X ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases h : coeffA δ g Z n = 0
          · simp [ha, coeffC, h]; positivity
          · obtain ⟨h1, -⟩ := (hfacts n).2.2 h
            obtain ⟨h0, hhalf, -⟩ := hfacts n
            have hX0 : 0 < X := by linarith
            have hn : 0 < (n : ℝ) := by linarith
            simp only [ha, coeffC, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg h0]
            rw [mul_pow, inv_pow]
            have : coeffA δ g Z n ^ 2 ≤ 1 / 4 := by nlinarith
            have : ((n : ℝ) ^ 2)⁻¹ ≤ (X ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_left₀ hX0.le h1 2)
            calc coeffA δ g Z n ^ 2 * ((n : ℝ) ^ 2)⁻¹ ≤ 1 / 4 * (X ^ 2)⁻¹ :=
                  mul_le_mul (by assumption) this (by positivity) (by norm_num)
              _ = _ := by field_simp
      _ = (N + 1) / (4 * X ^ 2) := by simp; ring
      _ ≤ 1 / Z := by
          have hX0 : 0 < X := by linarith
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
  have hint := hC N T a hN1 (by linarith) hsupp
  simp_rw [hL]
  refine hint.trans ?_
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by positivity
  have hZpos : 0 < Z := by linarith
  calc C * (T + N) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2
      ≤ |C| * (T + N) * (1 / Z) := by
        have h0 : 0 ≤ T + N := by positivity
        calc C * (T + N) * _ ≤ |C| * (T + N) * _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h0) hsum0
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ |C| * (2 * (T + Z)) * (1 / Z) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        positivity
    _ = 2 * |C| * (T + Z) / Z := by ring

/-- The eventual parameter facts behind `variance_small`. -/
theorem variance_params {δ κ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hκ : 0 < κ) :
    ∀ᶠ Z : ℝ in atTop, 16 ≤ Z ∧ 1 ≤ Real.log Z ∧ 2 ≤ paramX δ Z ∧ 2 ≤ paramH1 δ Z ∧
      δ * √Z / 16 ≤ paramH1 δ Z ∧ paramH1 δ Z ≤ δ * √Z / 8 ∧ paramH1 δ Z ≤ paramH2 δ κ Z ∧
      1 ≤ paramT0 κ Z ∧ 8 * paramT0 κ Z ≤ √Z := by
  have hL9 : Tendsto (fun Z : ℝ => Real.log Z ^ ((9 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hs : Tendsto (fun Z : ℝ => δ * √Z) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hδ
  filter_upwards [eventually_ge_atTop 16, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hL9.eventually_ge_atTop (12 * κ), hs.eventually_ge_atTop 64,
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.log 8 + 4)] with Z hZ hlZ h9 hδs hl8
  have hZ0 : 0 < Z := by linarith
  have hsZ : 0 < √Z := Real.sqrt_pos.2 hZ0
  have hZsq : √Z * √Z = Z := Real.mul_self_sqrt hZ0.le
  have hlZ0 : 0 < Real.log Z := by linarith
  -- `R = Z^{1/4}`
  set R := Real.exp (Real.log Z / 4) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hR2 : R * R = √Z := by
    rw [hR, ← Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hZ0]; ring_nf
  have hR8 : 8 ≤ R := by
    rw [hR, show (8 : ℝ) = Real.exp (Real.log 8) by rw [Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.2 (by linarith)
  have hT3 : paramT0 κ Z ^ 3 ≤ R := by
    rw [paramT0, ← Real.exp_nat_mul, hR]
    apply Real.exp_le_exp.2
    have hsplit : Real.log Z ^ ((1 : ℝ) / 10) * Real.log Z ^ ((9 : ℝ) / 10) = Real.log Z := by
      rw [← Real.rpow_add hlZ0]; norm_num
    have : 0 ≤ Real.log Z ^ ((1 : ℝ) / 10) := by positivity
    push_cast; nlinarith
  have hT1 : 1 ≤ paramT0 κ Z := by
    rw [paramT0]; exact Real.one_le_exp (by positivity)
  have hTR : paramT0 κ Z ≤ R := le_trans (le_self_pow₀ hT1 (by norm_num)) hT3
  have hX : paramX δ Z = (1 - δ / 2) * Z := rfl
  have hH1lo : paramH1 δ Z ≥ δ * √Z / 8 - 2 := by
    unfold paramH1 paramH
    have := Nat.lt_floor_add_one (δ / 4 * √Z / 2)
    linarith
  have hH1hi : paramH1 δ Z ≤ δ * √Z / 8 := by
    unfold paramH1 paramH
    have := Nat.floor_le (show 0 ≤ δ / 4 * √Z / 2 by positivity)
    linarith
  refine ⟨hZ, hlZ, by rw [hX]; nlinarith, by linarith, by linarith, hH1hi, ?_, hT1, ?_⟩
  · -- `h₁ ≤ √Z ≤ h₂`
    have h2 : √Z ≤ paramH2 δ κ Z := by
      unfold paramH2
      rw [le_div_iff₀ (by positivity), hX]
      have : √Z * paramT0 κ Z ^ 3 ≤ √Z * R := mul_le_mul_of_nonneg_left hT3 hsZ.le
      have : √Z * R ≤ (1 - δ / 2) * Z := by
        rw [show √Z * R = R * R * R by rw [← hR2], show Z = R * R * (R * R) by rw [hR2, hZsq]]
        have h3 : 0 < R * R * R := by positivity
        have h4 := mul_le_mul_of_nonneg_left hR8 h3.le
        have h5 : 0 ≤ (1 - δ / 2 - 7 / 8) * (R * R * R * R) :=
          mul_nonneg (by linarith) (by positivity)
        nlinarith
      linarith
    have : δ * √Z / 8 ≤ √Z := by nlinarith
    linarith
  · nlinarith

/-- Compare `∫_S |f|²` with `c ∫_{-U}^{U} |g|²` from a pointwise bound on `S ⊆ [-U, U]`. -/
theorem setIntegral_normSq_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {S : Set ℝ}
    (hS : MeasurableSet S) {U c : ℝ} (hU : 0 ≤ U) (hc : 0 ≤ c) (hSU : S ⊆ Set.Icc (-U) U)
    (h : ∀ t ∈ S, ‖f t‖ ^ 2 ≤ c * ‖g t‖ ^ 2) :
    ∫ t in S, ‖f t‖ ^ 2 ≤ c * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
  have hf2 : Continuous fun t => ‖f t‖ ^ 2 := (continuous_norm.comp hf).pow 2
  have hg2 : Continuous fun t => ‖g t‖ ^ 2 := (continuous_norm.comp hg).pow 2
  have hIf : IntegrableOn (fun t => ‖f t‖ ^ 2) S :=
    (hf2.integrableOn_Icc (a := -U) (b := U)).mono_set hSU
  have hIg : IntegrableOn (fun t => ‖g t‖ ^ 2) (Set.Icc (-U) U) := hg2.integrableOn_Icc
  calc ∫ t in S, ‖f t‖ ^ 2 ≤ ∫ t in S, c * ‖g t‖ ^ 2 :=
        setIntegral_mono_on hIf ((hIg.mono_set hSU).const_mul c) hS h
    _ = c * ∫ t in S, ‖g t‖ ^ 2 := integral_const_mul c _
    _ ≤ c * ∫ t in Set.Icc (-U) U, ‖g t‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact setIntegral_mono_set hIg (Eventually.of_forall fun t => sq_nonneg _)
          (Eventually.of_forall hSU)
    _ = c * ∫ t in (-U)..U, ‖g t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

theorem continuous_primeQ (δ Z : ℝ) : Continuous fun t : ℝ => primeQ δ Z (1 + t * I) := by
  unfold primeQ
  refine continuous_finsetSum _ fun q hq => ?_
  have hq0 : (q : ℂ) ≠ 0 := by
    have := (Finset.mem_filter.1 hq).2.1.ne_zero; exact_mod_cast this
  exact (continuous_const.add (continuous_ofReal.mul continuous_const)).neg.const_cpow (Or.inl hq0)

theorem continuous_primeP (g : ℝ → ℝ) (Z : ℝ) : Continuous fun t : ℝ => primeP g Z (1 + t * I) := by
  unfold primeP
  refine continuous_finsetSum _ fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Finset.mem_filter.1 hp).2.ne_zero; exact_mod_cast this
  exact continuous_const.mul
    ((continuous_const.add (continuous_ofReal.mul continuous_const)).neg.const_cpow (Or.inl hp0))

set_option maxHeartbeats 3200000 in
/-- **W3 (Lemmas 4, 5, Proposition 6).**  `D ≤ C exp(−(κ/2)(log Z)^{1/10})` for large `Z`. -/
theorem variance_small (h1 : MR16Lemma14) (h2 : MontgomeryVaughanMVT) (hVK : SmoothPrimeSumVK)
    (hPNT : MediumPNTStatement) {δ κ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hκ : 0 < κ)
    (hκ' : κ ≤ 1) {g : ℝ → ℝ} (hg : Admissible δ g) :
    ∃ C : ℝ, ∀ᶠ Z : ℝ in atTop,
      variance δ κ g Z ≤ C * Real.exp (-(κ / 2) * Real.log Z ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C, hMR⟩ := h1
  obtain ⟨K₁, hP⟩ := primeP_small hVK hδ hδ' hκ hκ' hg
  obtain ⟨K₂, hQ⟩ := primeQ_meanSquare h2 hδ hδ'
  obtain ⟨K₃, hA⟩ := coeffC_meanSquare h2 hδ hδ' hg
  set K' : ℝ := 1 + K₁ ^ 2 * |K₂| * (16 / δ + 1) + (K₁ ^ 2 * |K₂| * (32 / δ + 2) + 48 * |K₃| / δ)
    with hK'
  refine ⟨|C| * K', ?_⟩
  filter_upwards [variance_params hδ hδ' hκ, hP, hQ, hA] with Z
    ⟨hZ, hlZ, hX2, hh1, hh1lo, hh1hi, hh12, hT1, hT8⟩ hPZ hQZ hAZ
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 < Z := by linarith
  have hsZ : 0 < √Z := Real.sqrt_pos.2 hZ0
  have hZsq : √Z * √Z = Z := Real.mul_self_sqrt hZ0.le
  have hlZ0 : 0 < Real.log Z := by linarith
  have hs4 : 4 ≤ √Z := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hZ
  have hXZ : paramX δ Z ≤ Z := by unfold paramX; nlinarith
  have hXZ' : Z / 2 ≤ paramX δ Z := by unfold paramX; nlinarith
  have hh2eq : paramH2 δ κ Z = paramX δ Z / paramT0 κ Z ^ 3 := rfl
  set X := paramX δ Z with hX
  set T0 := paramT0 κ Z with hT0
  set H1 := paramH1 δ Z with hH1
  set H2 := paramH2 δ κ Z with hH2
  set a := coeffC δ g Z with ha
  clear_value X T0 H1 H2
  have hT0pos : 0 < T0 := by linarith
  have hH1pos : 0 < H1 := by linarith
  -- `A = P Q / log Z`, continuity, and the pointwise bound
  have hAeq : ∀ t : ℝ, LSeries a (1 + t * I) =
      primeP g Z (1 + t * I) * primeQ δ Z (1 + t * I) / (Real.log Z : ℂ) := fun t =>
    LSeries_coeffC_eq hδ hδ' hZ1 hg _
  have hAcont : Continuous fun t : ℝ => LSeries a (1 + t * I) := by
    simp only [hAeq]
    exact ((continuous_primeP g Z).mul (continuous_primeQ δ Z)).div_const _
  have hApt : ∀ t : ℝ, T0 ≤ |t| → |t| ≤ 8 * X →
      ‖LSeries a (1 + t * I)‖ ^ 2 ≤ (K₁ / T0) ^ 2 * ‖primeQ δ Z (1 + t * I)‖ ^ 2 := by
    intro t ht1 ht2
    have hp := hPZ t ht1 ht2
    have hn : ‖LSeries a (1 + t * I)‖ ≤ K₁ / T0 * ‖primeQ δ Z (1 + t * I)‖ := by
      rw [hAeq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlZ0]
      rw [div_le_iff₀ hlZ0]
      have := mul_le_mul_of_nonneg_right hp (norm_nonneg (primeQ δ Z (1 + t * I)))
      have : 0 ≤ K₁ / T0 * ‖primeQ δ Z (1 + t * I)‖ :=
        le_trans (by positivity) this
      nlinarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  -- sizes
  have hU : X / H1 ≤ 16 * √Z / δ := by
    rw [div_le_div_iff₀ hH1pos hδ]
    have : X * δ ≤ √Z * √Z * δ := by rw [hZsq]; exact mul_le_mul_of_nonneg_right hXZ hδ.le
    nlinarith
  have hU1 : 1 ≤ X / H1 := by
    rw [le_div_iff₀ hH1pos]
    have : δ * √Z / 8 ≤ √Z := by nlinarith
    have : √Z ≤ Z / 2 := by nlinarith
    linarith
  have hU8 : X / H1 ≤ 8 * X := by
    rw [div_le_iff₀ hH1pos]; nlinarith
  have hT0U : T0 ≤ X / (2 * H1) := by
    rw [le_div_iff₀ (by positivity)]
    have : T0 * (2 * H1) ≤ √Z / 8 * (δ * √Z / 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have : √Z / 8 * (δ * √Z / 4) = δ * Z / 32 := by linear_combination δ / 32 * hZsq
    nlinarith
  have hK1sq : (K₁ / T0) ^ 2 ≤ K₁ ^ 2 / T0 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg _) hT0pos
    nlinarith
  -- the middle term
  set S := {t : ℝ | T0 ≤ |t| ∧ |t| ≤ X / H1} with hS
  have hSmeas : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hM : ∫ t in S, ‖LSeries a (1 + t * I)‖ ^ 2 ≤ K₁ ^ 2 * |K₂| * (16 / δ + 1) / T0 := by
    have hcmp := setIntegral_normSq_le hAcont (continuous_primeQ δ Z) hSmeas (U := X / H1) (by linarith)
      (sq_nonneg (K₁ / T0)) (fun t ht => ⟨by have := ht.2; rw [abs_le] at this; linarith,
        by have := ht.2; rw [abs_le] at this; linarith⟩)
      (fun t ht => hApt t ht.1 (ht.2.trans hU8))
    have hq := hQZ (X / H1) hU1
    have hr : K₂ * (X / H1 + √Z) / √Z ≤ |K₂| * (16 / δ + 1) := by
      rw [div_le_iff₀ hsZ]
      have : X / H1 + √Z ≤ (16 / δ + 1) * √Z := by
        have : 16 * √Z / δ = 16 / δ * √Z := by ring
        linarith
      calc K₂ * (X / H1 + √Z) ≤ |K₂| * (X / H1 + √Z) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |K₂| * ((16 / δ + 1) * √Z) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    calc _ ≤ (K₁ / T0) ^ 2 * ∫ t in (-(X / H1))..(X / H1), ‖primeQ δ Z (1 + t * I)‖ ^ 2 := hcmp
      _ ≤ (K₁ / T0) ^ 2 * (|K₂| * (16 / δ + 1)) :=
          mul_le_mul_of_nonneg_left (hq.trans hr) (sq_nonneg _)
      _ ≤ K₁ ^ 2 / T0 * (|K₂| * (16 / δ + 1)) :=
          mul_le_mul_of_nonneg_right hK1sq (by positivity)
      _ = _ := by ring
  -- the tail
  set B := (K₁ ^ 2 * |K₂| * (32 / δ + 2) + 48 * |K₃| / δ) / T0 with hB
  have hB0 : 0 ≤ K₁ ^ 2 * |K₂| * (32 / δ + 2) := by positivity
  have hB1 : 0 ≤ 48 * |K₃| / δ := by positivity
  have hTail : ∀ T : ℝ, X / (2 * H1) ≤ T →
      X / (H1 * T) * ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖LSeries a (1 + t * I)‖ ^ 2 ≤ B := by
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
    have hST : MeasurableSet {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have hSsub : {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T} ⊆ Set.Icc (-(2 * T)) (2 * T) := fun t ht =>
      ⟨by have := ht.2; rw [abs_le] at this; linarith,
        by have := ht.2; rw [abs_le] at this; linarith⟩
    have hXHT : X / (H1 * T) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hT; linarith
    have hXHT0 : 0 ≤ X / (H1 * T) := by positivity
    have hI0 : 0 ≤ ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖LSeries a (1 + t * I)‖ ^ 2 :=
      setIntegral_nonneg hST fun t _ => sq_nonneg _
    by_cases hT4 : T ≤ 4 * X
    · have hcmp := setIntegral_normSq_le hAcont (continuous_primeQ δ Z) hST (U := 2 * T)
        (by linarith) (sq_nonneg (K₁ / T0)) hSsub
        (fun t ht => hApt t (hT0U.trans (hT.trans ht.1)) (ht.2.trans (by linarith)))
      have hq := hQZ (2 * T) (by
        have : 1 ≤ X / (2 * H1) := by
          rw [le_div_iff₀ (by positivity)]
          have : δ * √Z / 4 ≤ √Z := by nlinarith
          have : √Z ≤ Z / 2 := by nlinarith
          linarith
        linarith)
      -- `X/(H1 T) · (2T + √Z)/√Z ≤ 32/δ + 2`
      have hfac : X / (H1 * T) * ((2 * T + √Z) / √Z) ≤ 32 / δ + 2 := by
        have e : X / (H1 * T) * ((2 * T + √Z) / √Z) = 2 * (X / H1) / √Z + X / (H1 * T) := by
          field_simp
        rw [e]
        have : 2 * (X / H1) / √Z ≤ 32 / δ := by
          rw [div_le_iff₀ hsZ]
          have : 32 / δ * √Z = 2 * (16 * √Z / δ) := by ring
          linarith
        linarith
      calc X / (H1 * T) * ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖LSeries a (1 + t * I)‖ ^ 2
          ≤ X / (H1 * T) * ((K₁ / T0) ^ 2 * (K₂ * (2 * T + √Z) / √Z)) :=
            mul_le_mul_of_nonneg_left (hcmp.trans
              (mul_le_mul_of_nonneg_left hq (sq_nonneg _))) hXHT0
        _ ≤ X / (H1 * T) * ((K₁ / T0) ^ 2 * (|K₂| * ((2 * T + √Z) / √Z))) := by
            apply mul_le_mul_of_nonneg_left _ hXHT0
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = (K₁ / T0) ^ 2 * |K₂| * (X / (H1 * T) * ((2 * T + √Z) / √Z)) := by ring
        _ ≤ (K₁ / T0) ^ 2 * |K₂| * (32 / δ + 2) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ ≤ K₁ ^ 2 / T0 * |K₂| * (32 / δ + 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hK1sq (abs_nonneg _)
        _ ≤ B := by
            rw [hB, add_div]
            have : 0 ≤ 48 * |K₃| / δ / T0 := by positivity
            have : K₁ ^ 2 / T0 * |K₂| * (32 / δ + 2) = K₁ ^ 2 * |K₂| * (32 / δ + 2) / T0 := by ring
            linarith
    · push Not at hT4
      have hcmp := setIntegral_normSq_le hAcont hAcont hST (U := 2 * T) (by linarith) zero_le_one
        hSsub (fun t _ => by rw [one_mul])
      have ha := hAZ (2 * T) (by linarith)
      have hfac : X / (H1 * T) * ((2 * T + Z) / Z) ≤ 3 / H1 := by
        have e : X / (H1 * T) * ((2 * T + Z) / Z) = 2 * X / (H1 * Z) + X / (H1 * T) := by
          field_simp
        rw [e]
        have h1' : 2 * X / (H1 * Z) ≤ 2 / H1 := by
          rw [div_le_div_iff₀ (by positivity) hH1pos]; nlinarith
        have h2' : X / (H1 * T) ≤ 1 / H1 := by
          rw [div_le_div_iff₀ (by positivity) hH1pos]; nlinarith
        have : 2 / H1 + 1 / H1 = 3 / H1 := by ring
        linarith
      have h3H : 3 / H1 ≤ 48 / (δ * √Z) := by
        rw [div_le_div_iff₀ hH1pos (by positivity)]; nlinarith
      have h48 : 48 / (δ * √Z) ≤ 48 / δ / T0 := by
        rw [div_div]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
      calc X / (H1 * T) * ∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}, ‖LSeries a (1 + t * I)‖ ^ 2
          ≤ X / (H1 * T) * (K₃ * (2 * T + Z) / Z) :=
            mul_le_mul_of_nonneg_left (hcmp.trans (by rw [one_mul]; exact ha)) hXHT0
        _ ≤ X / (H1 * T) * (|K₃| * ((2 * T + Z) / Z)) := by
            apply mul_le_mul_of_nonneg_left _ hXHT0
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = |K₃| * (X / (H1 * T) * ((2 * T + Z) / Z)) := by ring
        _ ≤ |K₃| * (48 / δ / T0) :=
            mul_le_mul_of_nonneg_left (hfac.trans (h3H.trans h48)) (abs_nonneg _)
        _ ≤ B := by
            rw [hB, add_div]
            have : |K₃| * (48 / δ / T0) = 48 * |K₃| / δ / T0 := by ring
            have : 0 ≤ K₁ ^ 2 * |K₂| * (32 / δ + 2) / T0 := by positivity
            linarith
  -- apply MR16
  have hnorm : ∀ m, ‖a m‖ ≤ 1 := fun m => by
    obtain ⟨h0, h12, -⟩ := coeffA_facts hδ hδ' hZ1 hg m
    rw [ha, coeffC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; linarith
  have hsupp : ∀ m : ℕ, ((m : ℝ) < X ∨ 4 * X < m) → a m = 0 := fun m hm => by
    by_contra hne
    have hne' : coeffA δ g Z m ≠ 0 := fun h0 => hne (by rw [ha, coeffC, h0, Complex.ofReal_zero])
    obtain ⟨-, -, h3⟩ := coeffA_facts hδ hδ' hZ1 hg m
    obtain ⟨hm1, hm2⟩ := h3 hne'
    rw [← hX] at hm1 hm2
    rcases hm with hm | hm <;> linarith
  have hmain := hMR X T0 H1 H2 a hX2 hT1 hh1 hh12 (le_of_eq hh2eq) hnorm hsupp B hTail
  rw [variance_eq_norm]
  rw [← hX, ← hH1, ← hH2]
  refine hmain.trans ?_
  have hM0 : 0 ≤ ∫ t in S, ‖LSeries a (1 + t * I)‖ ^ 2 := setIntegral_nonneg hSmeas fun t _ => sq_nonneg _
  have hsum : 1 / T0 + (∫ t in S, ‖LSeries a (1 + t * I)‖ ^ 2) + B ≤ K' / T0 := by
    rw [hK', hB]
    have : (1 + K₁ ^ 2 * |K₂| * (16 / δ + 1) + (K₁ ^ 2 * |K₂| * (32 / δ + 2) + 48 * |K₃| / δ)) / T0
        = 1 / T0 + K₁ ^ 2 * |K₂| * (16 / δ + 1) / T0 +
          (K₁ ^ 2 * |K₂| * (32 / δ + 2) + 48 * |K₃| / δ) / T0 := by ring
    rw [this]; linarith
  have hT0e : 1 / T0 = Real.exp (-κ * Real.log Z ^ ((1 : ℝ) / 10)) := by
    rw [hT0, paramT0, one_div, ← Real.exp_neg, neg_mul]
  have hexp : Real.exp (-κ * Real.log Z ^ ((1 : ℝ) / 10)) ≤
      Real.exp (-(κ / 2) * Real.log Z ^ ((1 : ℝ) / 10)) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ Real.log Z ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hlZ0.le _
    nlinarith
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  have hpos : 0 ≤ 1 / T0 + (∫ t in S, ‖LSeries a (1 + t * I)‖ ^ 2) + B := by positivity
  calc C * (1 / T0 + (∫ t in S, ‖LSeries a (1 + t * I)‖ ^ 2) + B)
      ≤ |C| * (1 / T0 + (∫ t in S, ‖LSeries a (1 + t * I)‖ ^ 2) + B) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hpos
    _ ≤ |C| * (K' / T0) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |C| * K' * (1 / T0) := by ring
    _ ≤ |C| * K' * Real.exp (-(κ / 2) * Real.log Z ^ ((1 : ℝ) / 10)) := by
        rw [hT0e]; exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-! ## Headline -/

/-- One geometric step of the window covering: `rZ + h(rZ) ≤ (1 + δ/2) Z` for `r = 1 + δ/4`. -/
theorem window_step {δ Z : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hZ : 2 ≤ Z) :
    (1 + δ / 4) * Z + paramH δ ((1 + δ / 4) * Z) ≤ (1 + δ / 2) * Z := by
  unfold paramH
  have : √((1 + δ / 4) * Z) ≤ Z := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  nlinarith

/-- **Covering by geometric windows.**  If every window `[Z + h, (1 + δ/2) Z]` carries at most `η Z`
elements of `E` for large `Z`, for every `η > 0`, then `E` has density zero. -/
theorem tendsto_density_zero_of_windows {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) (E : Set ℕ)
    (hW : ∀ η : ℝ, 0 < η → ∀ᶠ Z : ℝ in atTop,
      ({n : ℕ | n ∈ E ∧ Z + paramH δ Z ≤ n ∧ (n : ℝ) ≤ (1 + δ / 2) * Z}.ncard : ℝ) ≤ η * Z) :
    Tendsto (fun X : ℕ => ({n : ℕ | n ≤ X ∧ n ∈ E}.ncard : ℝ) / X) atTop (nhds 0) := by
  classical
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (by positivity),
    fun η hη => ?_⟩
  set r : ℝ := 1 + δ / 4 with hr
  have hr1 : 1 < r := by rw [hr]; linarith
  set η' : ℝ := η * (r - 1) / (4 * r) with hη'
  have hη'0 : 0 < η' := by rw [hη']; apply div_pos (mul_pos hη (by linarith)) (by linarith)
  obtain ⟨Z₁, hZ₁⟩ := eventually_atTop.1 (hW η' hη'0)
  set Z₀ : ℝ := max Z₁ (max 16 (4 / δ)) with hZ₀
  have hZ₀16 : 16 ≤ Z₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hZ₀δ : 1 ≤ Z₀ * (δ / 4) := by
    have : 4 / δ ≤ Z₀ := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hδ] at this; linarith
  set Zs : ℕ → ℝ := fun j => Z₀ * r ^ j with hZs
  have hZs_ge : ∀ j, Z₀ ≤ Zs j := fun j => le_mul_of_one_le_right (by linarith)
    (one_le_pow₀ hr1.le)
  have hZs_succ : ∀ j, Zs (j + 1) = r * Zs j := fun j => by simp only [hZs, pow_succ]; ring
  have hZs_big : ∀ j : ℕ, (j : ℝ) ≤ Zs j := fun j => by
    have h1 : 1 + (j : ℝ) * (δ / 4) ≤ r ^ j := by
      rw [hr]; exact one_add_mul_le_pow (by linarith) j
    have : (j : ℝ) ≤ Z₀ * (1 + j * (δ / 4)) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hH0 : ∀ Z : ℝ, 0 ≤ paramH δ Z := fun Z => by unfold paramH; positivity
  set W : ℝ → Set ℕ := fun Z => {n : ℕ | n ∈ E ∧ Z + paramH δ Z ≤ n ∧ (n : ℝ) ≤ (1 + δ / 2) * Z}
  have hWfin : ∀ Z, (W Z).Finite := fun Z =>
    (Set.finite_Iic ⌊(1 + δ / 2) * Z⌋₊).subset fun n hn => by
      simp only [Set.mem_Iic]; exact Nat.le_floor hn.2.2
  set N₀ : ℕ := ⌈Z₀ + paramH δ Z₀⌉₊ with hN₀
  set P : ℕ → ℕ → Prop := fun X j => Zs j + paramH δ (Zs j) ≤ X with hP
  -- the covering
  have hcover : ∀ X n : ℕ, n ∈ E → N₀ ≤ n → n ≤ X →
      ∃ j ≤ Nat.findGreatest (P X) X, n ∈ W (Zs j) := by
    intro X n hnE hn hnX
    set j := Nat.findGreatest (P n) n with hj
    have hP0 : P n 0 := by
      simp only [hP, hZs, pow_zero, mul_one]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hPj : P n j := Nat.findGreatest_spec (Nat.zero_le n) hP0
    have hjn : j ≤ n := Nat.findGreatest_le n
    refine ⟨j, Nat.le_findGreatest (hjn.trans hnX) ((show (P n j) from hPj).trans
      (by exact_mod_cast hnX)), hnE, hPj, ?_⟩
    by_contra hcon
    push Not at hcon
    have hstep := window_step hδ hδ' ((show (2 : ℝ) ≤ 16 by norm_num).trans
      (hZ₀16.trans (hZs_ge j)))
    rw [← hZs_succ] at hstep
    have hPj1 : P n (j + 1) := by simp only [hP]; linarith
    by_cases hj1 : j + 1 ≤ n
    · exact Nat.findGreatest_is_greatest (by omega) hj1 hPj1
    · have := hZs_big (j + 1)
      have : Zs (j + 1) ≤ n := le_trans (le_add_of_nonneg_right (hH0 _)) hPj1
      have : (n : ℝ) < (j + 1 : ℕ) := by exact_mod_cast (by omega : n < j + 1)
      linarith
  -- the count
  have hcount : ∀ X : ℕ, N₀ ≤ X →
      ({n : ℕ | n ≤ X ∧ n ∈ E}.ncard : ℝ) ≤ N₀ + η * X / 4 := by
    intro X hX
    set J := Nat.findGreatest (P X) X
    have hsub : {n : ℕ | n ≤ X ∧ n ∈ E} ⊆ Set.Iio N₀ ∪ ⋃ j ∈ Finset.range (J + 1), W (Zs j) := by
      intro n ⟨hnX, hnE⟩
      by_cases hn : n < N₀
      · exact Or.inl hn
      · obtain ⟨j, hj, hW'⟩ := hcover X n hnE (by omega) hnX
        exact Or.inr (Set.mem_biUnion (Finset.mem_range.2 (by omega)) hW')
    have hfin : (Set.Iio N₀ ∪ ⋃ j ∈ Finset.range (J + 1), W (Zs j)).Finite :=
      (Set.finite_Iio N₀).union (Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => hWfin _)
    have h1 := Set.ncard_le_ncard hsub hfin
    have h2 := Set.ncard_union_le (Set.Iio N₀) (⋃ j ∈ Finset.range (J + 1), W (Zs j))
    have h3 := Finset.set_ncard_biUnion_le (Finset.range (J + 1)) (fun j => W (Zs j))
    have hN : (Set.Iio N₀).ncard = N₀ := by
      rw [show Set.Iio N₀ = ↑(Finset.range N₀) by ext; simp, Set.ncard_coe_finset,
        Finset.card_range]
    have hsumW : (∑ j ∈ Finset.range (J + 1), ((W (Zs j)).ncard : ℝ)) ≤
        ∑ j ∈ Finset.range (J + 1), η' * Zs j :=
      Finset.sum_le_sum fun j _ => hZ₁ (Zs j) ((le_max_left _ _).trans (hZs_ge j))
    have hgeom : ∑ j ∈ Finset.range (J + 1), Zs j ≤ r * Zs J / (r - 1) := by
      simp only [hZs]
      rw [← Finset.mul_sum, geom_sum_eq hr1.ne', ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have : 0 ≤ Z₀ := by linarith
      rw [pow_succ]
      nlinarith [pow_pos (show 0 < r by linarith) J]
    have hJX : Zs J ≤ X := by
      have hP0 : P X 0 := by
        simp only [hP, hZs, pow_zero, mul_one]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hX)
      have := Nat.findGreatest_spec (Nat.zero_le X) hP0
      exact le_trans (le_add_of_nonneg_right (hH0 _)) this
    have hcast : ((⋃ j ∈ Finset.range (J + 1), W (Zs j)).ncard : ℝ) ≤
        ∑ j ∈ Finset.range (J + 1), ((W (Zs j)).ncard : ℝ) := by exact_mod_cast h3
    have : η' * (r * Zs J / (r - 1)) ≤ η * X / 4 := by
      rw [hη']
      have hr0 : r - 1 ≠ 0 := ne_of_gt (by linarith)
      have hr0' : r ≠ 0 := ne_of_gt (by linarith)
      have : η * (r - 1) / (4 * r) * (r * Zs J / (r - 1)) = η * Zs J / 4 := by
        field_simp
      rw [this]; nlinarith
    calc ({n : ℕ | n ≤ X ∧ n ∈ E}.ncard : ℝ)
        ≤ ((Set.Iio N₀ ∪ ⋃ j ∈ Finset.range (J + 1), W (Zs j)).ncard : ℝ) := by exact_mod_cast h1
      _ ≤ (Set.Iio N₀).ncard + ((⋃ j ∈ Finset.range (J + 1), W (Zs j)).ncard : ℝ) := by
          exact_mod_cast h2
      _ ≤ N₀ + η' * (r * Zs J / (r - 1)) := by
          rw [hN]
          have := hsumW.trans_eq (Finset.mul_sum _ _ _).symm
          have := mul_le_mul_of_nonneg_left hgeom hη'0.le
          linarith
      _ ≤ N₀ + η * X / 4 := by linarith
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop ⌈4 * N₀ / η⌉₊] with X hX hX'
  have hX0 : (0 : ℝ) < X := by
    have : 0 < X := lt_of_le_of_lt (Nat.zero_le _) hX'
    exact_mod_cast this
  have hXb : 4 * N₀ / η < X := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hX')
  rw [div_lt_iff₀ hX0]
  have := hcount X hX
  rw [div_lt_iff₀ hη] at hXb
  nlinarith

/-- `(log Z)^4 exp(−a (log Z)^{1/10}) → 0`. -/
theorem tendsto_log_pow_four_mul_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℝ => Real.log Z ^ 4 * Real.exp (-a * Real.log Z ^ ((1 : ℝ) / 10)))
      atTop (nhds 0) := by
  have hu : Tendsto (fun Z : ℝ => Real.log Z ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hv : Tendsto (fun v : ℝ => v ^ 40 * Real.exp (-a * v)) atTop (nhds 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 40).comp (tendsto_id.const_mul_atTop ha)
    have h' := h.const_mul (1 / a ^ 40)
    rw [mul_zero] at h'
    refine h'.congr fun v => ?_
    simp only [Function.comp, id]
    field_simp
  refine (hv.comp hu).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Z hZ
  simp only [Function.comp]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_nonneg hZ)]
  norm_num

/-- **Theorem A (Lean form): `F(n) ≥ n + (1 − δ)√n` for almost all `n`**, i.e. the graph node
`AlmostAllF385`, from the four literature Props. -/
theorem almost_all_F385 (h1 : MR16Lemma14) (h2 : MontgomeryVaughanMVT) (h3 : VKZeroFreeLogDeriv)
    (h4 : MediumPNTStatement) : AlmostAllF385 := by
  intro δ hδ hδ'
  obtain ⟨g, hg⟩ := exists_admissible hδ hδ'
  obtain ⟨κ₀, hκ₀, hW2'⟩ := longAverage_lower h4 hδ hδ'
  have hκ : 0 < min κ₀ 1 := lt_min hκ₀ one_pos
  obtain ⟨c₁, hc₁, hlong⟩ := hW2' (min κ₀ 1) hκ (min_le_left _ _) g hg
  obtain ⟨C, hvar⟩ := variance_small h1 h2 (smoothPrimeSumVK_of_VKZ h3) h4 hδ hδ' hκ
    (min_le_right _ _) hg
  have hbad := card_badWindow_le hδ hδ' hκ (min_le_right _ _) hg
  set κ := min κ₀ 1
  refine tendsto_density_zero_of_windows hδ hδ' {n | (F n : ℝ) < n + (1 - δ) * √n} ?_
  intro η hη
  have hε := (tendsto_log_pow_four_mul_exp (show 0 < κ / 2 by positivity)).const_mul
    (2 * C / (c₁ * δ) ^ 2)
  rw [mul_zero] at hε
  filter_upwards [hbad, hlong, hvar, hε.eventually (eventually_lt_nhds hη),
    eventually_gt_atTop 1] with Z hb hl hv hε' hZ
  have hset : {n : ℕ | (F n : ℝ) < n + (1 - δ) * √n ∧ Z + paramH δ Z ≤ n ∧
      (n : ℝ) ≤ (1 + δ / 2) * Z} = badWindow δ Z := by
    ext n; simp only [badWindow, Set.mem_ofPred_eq]; tauto
  rw [hset]
  have hlZ : 0 < Real.log Z := Real.log_pos hZ
  set μ := c₁ * δ / Real.log Z ^ 2 with hμ
  have hμ0 : 0 < μ := by positivity
  have hb' := hb μ hμ0 hl
  have hD0 : 0 ≤ variance δ κ g Z := by
    unfold variance
    have : 0 < paramX δ Z := by unfold paramX; nlinarith
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hX : paramX δ Z ≤ Z := by unfold paramX; nlinarith
  have hX0 : 0 ≤ paramX δ Z := by unfold paramX; nlinarith
  set e := Real.exp (-(κ / 2) * Real.log Z ^ ((1 : ℝ) / 10))
  have hCe : 0 ≤ C * e := hD0.trans hv
  calc ((badWindow δ Z).ncard : ℝ) ≤ 2 * paramX δ Z * variance δ κ g Z / μ ^ 2 := hb'
    _ ≤ 2 * Z * (C * e) / μ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have := mul_le_mul hX hv hD0 (by linarith)
        linarith
    _ = Z * (2 * C / (c₁ * δ) ^ 2 * (Real.log Z ^ 4 * e)) := by
        rw [hμ]; field_simp
    _ ≤ η * Z := by rw [mul_comm η]; exact mul_le_mul_of_nonneg_left hε'.le (by linarith)

end LeanFormalizations.Erdos385
