/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.TowerBound
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stabilization from the path-revealed tower bound

`ae_eventually_binary_of_towerBound` turns the tower bound of `TowerBound.lean`
into almost-sure eventual binarity of the Gilbreath diagonal, with explicit
constants: inputs eventually below `n / K + 1`, and 2-separated masses
eventually at most `θ`, where `c * (θ / x) ^ K < 1` for an admissible pair
`(x, c)` of the level generating function.

`chtTheoremOneThree` then proves the cited statement `CHTTheoremOneThree`
(Chase–Hunter–Tao, arXiv:2607.08712, Theorem 1.3) outright.  The proof follows
their tower strategy with two changes: the inputs are revealed along the
tower's own path, and the bound is applied on the event that the inputs are
small, so no truncated copy of the inputs is needed.
-/

namespace LeanFormalizations.Gilbreath

universe u

open MeasureTheory ProbabilityTheory Finset Filter

/-- A geometric series in the floor exponent `n / K` is summable. -/
theorem summable_pow_div (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) (hK : 1 ≤ K) :
    Summable (fun n : ℕ ↦ r ^ (n / K)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = max (1 - (1 - r) / K) (1 / 2) := ⟨_, rfl⟩
  have hfrac0 : 0 < (1 - r) / K := div_pos (by linarith) hKpos
  have hfrac1 : (1 - r) / K ≤ 1 := by
    rw [div_le_one hKpos]
    linarith
  have hq0 : 0 < q := by
    rw [hqdef]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := by
    rw [hqdef]
    exact max_lt (by linarith) (by norm_num)
  have hqK : r ≤ q ^ K := by
    have hb := one_add_mul_le_pow (a := -((1 - r) / K)) (by linarith) K
    have h1 : 1 + (K : ℝ) * -((1 - r) / K) = r := by
      field_simp
      ring
    rw [h1] at hb
    refine hb.trans (pow_le_pow_left₀ (by linarith) ?_ K)
    rw [hqdef]
    exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
  have hgeo : Summable (fun n : ℕ ↦ q ^ n / q ^ K) :=
    (summable_geometric_of_lt_one hq0.le hq1).div_const _
  refine hgeo.of_nonneg_of_le (fun n ↦ pow_nonneg hr0 _) (fun n ↦ ?_)
  rw [le_div_iff₀ (pow_pos hq0 K)]
  have hexp : n ≤ K * (n / K) + K :=
    (Nat.div_add_mod n K).symm.le.trans
      (Nat.add_le_add_left (Nat.mod_lt n (by omega)).le _)
  calc r ^ (n / K) * q ^ K ≤ (q ^ K) ^ (n / K) * q ^ K := by
        gcongr
    _ = q ^ (K * (n / K) + K) := by rw [← pow_mul, ← pow_add]
    _ ≤ q ^ n := pow_le_pow_of_le_one hq0.le hq1.le hexp

/-- The tower-count growth `c ^ (n / K)` is beaten by `η ^ n` once
`c * η ^ K < 1`. -/
theorem summable_floorPow_mul_pow (c η : ℝ) (K : ℕ) (hK : 1 ≤ K) (hc : 1 ≤ c)
    (hη : 0 ≤ η) (hcrit : c * η ^ K < 1) :
    Summable (fun n : ℕ ↦ c ^ (n / K) * η ^ n) := by
  have hηK0 : 0 ≤ η ^ K := pow_nonneg hη K
  have hη1 : η ≤ 1 := by
    by_contra h
    have hgt : 1 ≤ η := (not_le.mp h).le
    have h1 : 1 ≤ η ^ K := one_le_pow₀ hgt
    nlinarith
  have hc0 : 0 ≤ c := by linarith
  refine (summable_pow_div (c * η ^ K) (mul_nonneg hc0 hηK0) hcrit K hK).of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg hc0 _) (pow_nonneg hη _)) (fun n ↦ ?_)
  rw [mul_pow, ← pow_mul]
  have hle : η ^ n ≤ η ^ (K * (n / K)) := pow_le_pow_of_le_one hη hη1 (Nat.mul_div_le n K)
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg hc0 _)

/-- **Quantitative stabilization.**  Let `(x, c)` be admissible for the level
generating function, and let `c * (θ / x) ^ K < 1`.  If independent inputs
are almost surely eventually at most `n / K + 1`, and eventually every
2-separated set has mass at most `θ`, then the Gilbreath diagonal is almost
surely eventually `{0, 1}`-valued.

The diagonal is 0-indexed and includes row `0`. -/
theorem ae_eventually_binary_of_towerBound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X μ)
    (θ x c : ℝ) (K : ℕ) (hK : 1 ≤ K) (hx0 : 0 < x) (hx1 : x ≤ 1) (hc : 2 ≤ c)
    (hF : ∀ m : ℕ, ∑ s ∈ range m, ((s : ℝ) + 2) * x ^ (s + 1) ≤ c - 1)
    (hθ : 0 ≤ θ) (hcrit : c * (θ / x) ^ K < 1)
    (henv : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ n / K + 1)
    (hgap : ∀ᶠ n in atTop, ∀ A : Set ℤ, TwoSeparated A →
      μ.real {ω | (X n ω : ℤ) ∈ A} ≤ θ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, diag (fun j ↦ X j ω) n ∈ ({0, 1} : Set ℕ) := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hgap
  obtain ⟨ρ, hρge, hρlt⟩ : ∃ ρ : ℕ → ℝ, (∀ n, n₀ ≤ n → ρ n = θ) ∧ (∀ n, n < n₀ → ρ n = 1) :=
    ⟨fun n ↦ if n₀ ≤ n then θ else 1, fun n hn ↦ ite_eq_left hn,
      fun n hn ↦ ite_eq_right (by omega)⟩
  have hρ : ∀ n (A : Set ℤ), TwoSeparated A → μ.real {ω | (X n ω : ℤ) ∈ A} ≤ ρ n := by
    intro n A hA
    rcases le_or_gt n₀ n with h | h
    · rw [hρge n h]
      exact hn₀ n h A hA
    · rw [hρlt n h]
      exact measureReal_le_one
  have hprod : ∀ m, ∏ t ∈ range m, ρ t = θ ^ (m - n₀) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [prod_range_succ, ih]
        rcases le_or_gt n₀ m with h | h
        · rw [hρge m h, show m + 1 - n₀ = m - n₀ + 1 by omega, pow_succ]
        · rw [hρlt m h, mul_one, show m + 1 - n₀ = 0 by omega, show m - n₀ = 0 by omega]
  have hη0 : 0 ≤ θ / x := div_nonneg hθ hx0.le
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have hc0 : (0 : ℝ) ≤ c := by linarith
  obtain ⟨Bad, hBad⟩ : ∃ Bad : ℕ → Set Ω, ∀ n, Bad n =
      {ω | 2 ≤ diag (fun j ↦ X j ω) n ∧ ∀ j ≤ n, X j ω ≤ n / K + 1} := ⟨_, fun _ ↦ rfl⟩
  have hbound : ∀ n, μ.real (Bad n) ≤ c ^ (n / K) * (θ ^ (n + 1 - n₀) / x ^ (n + 1)) := by
    intro n
    have h := measureReal_diag_nonbinary_le μ X hX hindep ρ hρ x c hx0 hx1 hc hF n (n / K + 1)
    rw [hprod, Nat.add_sub_cancel] at h
    rw [hBad]
    exact h
  have hsumb : Summable (fun n : ℕ ↦ c ^ (n / K) * (θ ^ (n + 1 - n₀) / x ^ (n + 1))) := by
    rw [← summable_nat_add_iff n₀]
    have hbase := (summable_floorPow_mul_pow c (θ / x) K hK hc1 hη0 hcrit).mul_left
      (c ^ (n₀ / K + 1) * (θ / x ^ (n₀ + 1)))
    refine hbase.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · exact mul_nonneg (pow_nonneg hc0 _)
        (div_nonneg (pow_nonneg hθ _) (pow_pos hx0 _).le)
    · have hdiv : (n + n₀) / K ≤ n / K + (n₀ / K + 1) := by
        have h1 := Nat.lt_mul_div_succ n (show 0 < K by omega)
        have h2 := Nat.lt_mul_div_succ n₀ (show 0 < K by omega)
        have h3 : n + n₀ < K * (n / K + (n₀ / K + 1) + 1) := by
          calc n + n₀ < K * (n / K + 1) + K * (n₀ / K + 1) := Nat.add_lt_add h1 h2
            _ = K * (n / K + (n₀ / K + 1) + 1) := by ring
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h3)
      have hpow : c ^ ((n + n₀) / K) ≤ c ^ (n / K) * c ^ (n₀ / K + 1) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hc1 hdiv
      have hθx : θ ^ (n + n₀ + 1 - n₀) / x ^ (n + n₀ + 1) =
          θ / x ^ (n₀ + 1) * (θ / x) ^ n := by
        rw [show n + n₀ + 1 - n₀ = n + 1 by omega, show n + n₀ + 1 = n + (n₀ + 1) by omega,
          pow_add x n (n₀ + 1), div_pow, pow_succ]
        field_simp
      rw [hθx]
      have hnn : 0 ≤ θ / x ^ (n₀ + 1) * (θ / x) ^ n :=
        mul_nonneg (div_nonneg hθ (pow_pos hx0 _).le) (pow_nonneg hη0 _)
      calc c ^ ((n + n₀) / K) * (θ / x ^ (n₀ + 1) * (θ / x) ^ n)
          ≤ c ^ (n / K) * c ^ (n₀ / K + 1) * (θ / x ^ (n₀ + 1) * (θ / x) ^ n) :=
            mul_le_mul_of_nonneg_right hpow hnn
        _ = c ^ (n₀ / K + 1) * (θ / x ^ (n₀ + 1)) * (c ^ (n / K) * (θ / x) ^ n) := by ring
  have hs : Summable (fun n ↦ μ.real (Bad n)) :=
    hsumb.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbound
  have ht : (∑' n : ℕ, μ (Bad n)) ≠ ⊤ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem ht, henv] with ω hbad he
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hbad
  refine eventually_atTop.2 ⟨max N' (max N (K * (range N).sup (fun j ↦ X j ω))), fun n hn ↦ ?_⟩
  have hn1 : N' ≤ n := (le_max_left _ _).trans hn
  have hn2 : N ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : K * (range N).sup (fun j ↦ X j ω) ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have henvn : ∀ j ≤ n, X j ω ≤ n / K + 1 := by
    intro j hj
    rcases le_or_gt N j with h | h
    · exact (hN j h).trans (Nat.add_le_add_right (Nat.div_le_div_right hj) 1)
    · have h1 : X j ω ≤ (range N).sup (fun j ↦ X j ω) :=
        Finset.le_sup (f := fun j ↦ X j ω) (mem_range.mpr h)
      have h2 : (range N).sup (fun j ↦ X j ω) ≤ n / K :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hn3)
      omega
  have hnot := hN' n hn1
  rw [hBad] at hnot
  have hlt : ¬2 ≤ diag (fun j ↦ X j ω) n := fun h2 ↦ hnot ⟨h2, henvn⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- **Limit of the tower criterion (negative result).**  With the optimal
admissible constant `c = (1 - x)⁻²` and 2-separated mass `1/2`, the criterion
`c * (θ / x) ^ K < 1` fails at `K = 6` for every `x`.  The tower count
therefore certifies slope `1/7` and cannot certify slope `1/6`.

The inequality is `8 x³ (1 - x) ≤ 1`, with equality nowhere and maximum
`27/32` at `x = 3/4`. -/
theorem towerCriterion_fails_at_six (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    1 ≤ ((1 - x) ^ 2)⁻¹ * ((1 / 2) / x) ^ 6 := by
  have hpoly : 8 * x ^ 3 * (1 - x) ≤ 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x / 2 - 1 / 4), sq_nonneg (x - 1 / 2)]
  have hnn : 0 ≤ 8 * x ^ 3 * (1 - x) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx0.le 3)) (by linarith)
  have hsq : (8 * x ^ 3 * (1 - x)) ^ 2 ≤ 1 := pow_le_one₀ hnn hpoly
  have hy : 0 < (1 - x) ^ 2 := pow_pos (by linarith) 2
  have hx6 : 0 < (2 * x) ^ 6 := pow_pos (by linarith) 6
  have heq : ((1 - x) ^ 2)⁻¹ * ((1 / 2) / x) ^ 6 = ((1 - x) ^ 2 * (2 * x) ^ 6)⁻¹ := by
    field_simp
  rw [heq, one_le_inv₀ (mul_pos hy hx6)]
  calc (1 - x) ^ 2 * (2 * x) ^ 6 = (8 * x ^ 3 * (1 - x)) ^ 2 := by ring
    _ ≤ 1 := hsq

/-- A union bound over all `2 ^ n` parent/child paths against the best
per-path bound `(1/2) ^ n` is never below one. -/
theorem rawPathUnion_trivial (n : ℕ) : (1 : ℝ) ≤ 2 ^ n * (1 / 2) ^ n := by
  rw [← mul_pow]
  norm_num

/-- **Chase–Hunter–Tao Theorem 1.3.**  The cited hypothesis
`CHTTheoremOneThree` holds.  For `ε ≤ 1/2` the proof uses `x = 1 - ε/2`,
`c = (ε/2)⁻²` and `δ = 1 / K` with `c * ((1 - ε) / x) ^ K < 1`; for `ε > 1/2`
the hypothesis on 2-separated sets cannot hold, because the even and the odd
integers are 2-separated. -/
theorem chtTheoremOneThree : CHTTheoremOneThree.{u} := by
  intro ε hε
  by_cases hε2 : ε ≤ 1 / 2
  · have hx0 : (0 : ℝ) < 1 - ε / 2 := by linarith
    have hx1 : (1 : ℝ) - ε / 2 < 1 := by linarith
    have hθ0 : (0 : ℝ) ≤ 1 - ε := by linarith
    have hη0 : 0 ≤ (1 - ε) / (1 - ε / 2) := div_nonneg hθ0 hx0.le
    have hη1 : (1 - ε) / (1 - ε / 2) < 1 := by
      rw [div_lt_one hx0]
      linarith
    have hy : (1 : ℝ) - (1 - ε / 2) = ε / 2 := by ring
    have hcpos : (0 : ℝ) < ((1 - (1 - ε / 2)) ^ 2)⁻¹ := by
      rw [hy]
      positivity
    have hc2 : (2 : ℝ) ≤ ((1 - (1 - ε / 2)) ^ 2)⁻¹ := by
      rw [hy, ← one_div, le_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hcpos) hη1
    have hcrit : ((1 - (1 - ε / 2)) ^ 2)⁻¹ * ((1 - ε) / (1 - ε / 2)) ^ (K₀ + 1) < 1 := by
      have hle : ((1 - ε) / (1 - ε / 2)) ^ (K₀ + 1) ≤ ((1 - ε) / (1 - ε / 2)) ^ K₀ :=
        pow_le_pow_of_le_one hη0 hη1.le (Nat.le_succ K₀)
      have hlt := hle.trans_lt hK₀
      calc ((1 - (1 - ε / 2)) ^ 2)⁻¹ * ((1 - ε) / (1 - ε / 2)) ^ (K₀ + 1)
          < ((1 - (1 - ε / 2)) ^ 2)⁻¹ * (((1 - (1 - ε / 2)) ^ 2)⁻¹)⁻¹ :=
            mul_lt_mul_of_pos_left hlt hcpos
        _ = 1 := mul_inv_cancel₀ hcpos.ne'
    have hKpos : (0 : ℝ) < ((K₀ + 1 : ℕ) : ℝ) := by positivity
    refine ⟨1 / ((K₀ + 1 : ℕ) : ℝ), by positivity, ?_⟩
    intro Ω _ μ _ X hX hindep henv hgap
    have henv' : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω ≤ n / (K₀ + 1) + 1 := by
      filter_upwards [henv] with ω hω
      refine hω.mono (fun n hn ↦ ?_)
      have h1 : (X n ω : ℝ) * ((K₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hKpos] at hn
        exact hn
      have h2 : X n ω * (K₀ + 1) ≤ n + 1 := by exact_mod_cast h1
      have h3 : X n ω ≤ (n + 1) / (K₀ + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr h2
      have h4 : (n + 1) / (K₀ + 1) ≤ n / (K₀ + 1) + 1 := by
        have h5 := Nat.lt_mul_div_succ n (show 0 < K₀ + 1 by omega)
        have h6 : n + 1 < (K₀ + 1) * (n / (K₀ + 1) + 1 + 1) := by
          calc n + 1 < (K₀ + 1) * (n / (K₀ + 1) + 1) + (K₀ + 1) := by omega
            _ = (K₀ + 1) * (n / (K₀ + 1) + 1 + 1) := by ring
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h6)
      exact h3.trans h4
    have h := ae_eventually_binary_of_towerBound μ X hX hindep (1 - ε) (1 - ε / 2)
      (((1 - (1 - ε / 2)) ^ 2)⁻¹) (K₀ + 1) (by omega) hx0 hx1.le hc2
      (levelSeries_le (1 - ε / 2) hx0.le hx1) hθ0 hcrit henv' hgap
    filter_upwards [h] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    exact eventually_atTop.2 ⟨N, fun i hi ↦ hN (i + 1) (by omega)⟩
  · refine ⟨1, one_pos, ?_⟩
    intro Ω _ μ _ X hX hindep henv hgap
    exfalso
    obtain ⟨n, hn⟩ := hgap.exists
    have h0 := hn {z : ℤ | z % 2 = 0} (by
      intro z hz hz'
      change z % 2 = 0 at hz
      change (z + 1) % 2 = 0 at hz'
      omega)
    have h1 := hn {z : ℤ | z % 2 = 1} (by
      intro z hz hz'
      change z % 2 = 1 at hz
      change (z + 1) % 2 = 1 at hz'
      omega)
    have hcover : (Set.univ : Set Ω) ⊆ {ω | (X n ω : ℤ) ∈ {z : ℤ | z % 2 = 0}} ∪
        {ω | (X n ω : ℤ) ∈ {z : ℤ | z % 2 = 1}} := by
      intro ω _
      have : (X n ω : ℤ) % 2 = 0 ∨ (X n ω : ℤ) % 2 = 1 := by omega
      exact this
    have hone : (1 : ℝ) ≤ μ.real {ω | (X n ω : ℤ) ∈ {z : ℤ | z % 2 = 0}} +
        μ.real {ω | (X n ω : ℤ) ∈ {z : ℤ | z % 2 = 1}} := by
      have h := (measureReal_mono hcover (measure_ne_top μ _)).trans (measureReal_union_le _ _)
      rwa [probReal_univ] at h
    linarith [not_le.mp hε2]

end LeanFormalizations.Gilbreath
