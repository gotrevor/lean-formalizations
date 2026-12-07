/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# Champernowne's constant is transcendental (Mahler 1937), via Roth

`C₁₀ = 0.123456789101112…`, i.e. `∑ n / 10^{L(n)}`, where `L(n)` is the number of digits of
`1, 2, …, n` written in a row, so `n` occupies the digits ending at position `L(n)`.

## Route (phase 18)

Let `N = L(10^{k−1} − 1)` be the number of digits used by the `(k−1)`-digit numbers, and let
`a = 10^{k−1}`, `x = 10^{−k}`.  The `k`-digit block `a, a+1, a+2, …` is the start of
`∑_{j ≥ 0} (a + j) x^{j+1} = a x/(1−x) + x²/(1−x)²`, a rational with denominator dividing
`(10^k − 1)²`.  So `p_k/q_k := C_N + 10^{−N}·(that rational)`, with `C_N` the first `N` digits, has
`q_k ∣ 10^N (10^k − 1)²` and agrees with `C` until the `k`-digit block runs out, at digit about
`N + 9k·10^{k−1}`.  Numerically (`scripts/champernowne-approx.py`), `−log|C − p_k/q_k| / log q_k`
is `16.2, 15.0, 13.4` for `k = 2, 3, 4`, decreasing to Amou's irrationality measure `10` (1991).
Anything above `2 + δ` for infinitely many distinct `p_k/q_k` contradicts `Roth1955`.

## Result (phase 18): all four statements are PROVED and axiom-clean.

The route walked, with `m := k − 1` so the block is the `(m+1)`-digit numbers, `a = 10^m`,
`T = 10^{m+1}`, `B = 9·10^m`, `N = blockStart m = digitsUpTo (10^m − 1)`:

* `digitsUpTo_block` — inside the block, `digitsUpTo (10^m + j) = N + (m+1)(j+1)`; hence
  `blockStart_succ : N_{m+1} = N_m + (m+1)·9·10^m`.
* `cterm_succ_lt : cterm (n+1) < 10^{−digitsUpTo n}` — the single estimate behind summability
  and every tail bound (`n < 10^{len n}`).
* `champApprox m = champNum m / champDen m` with `champDen m = 10^N (T−1)²`, where
  `champNum` reuses `prefixNum` (the integer `123…K`) via `cpartial_eq`.
* `champ_sub_approx` — the master identity `C − p_m/q_m = ctail (T−1) − gtail m`.
* Bounds: `10^{−N_{m+1}} ≤ gtail m ≤ 2·10^{−N_{m+1}}` and `ctail (T−1) ≤ (1/5)·10^{−N_{m+1}}`.
  The gap between the two leading terms (`10^{−N_{m+1}}` vs `10^{−N_{m+1}−1}`) is what makes
  `C − p_m/q_m` *strictly negative*, which is where both irrationality and injectivity come from.
* `champ_exponent : 3·(N_m + 2m + 2) + 1 ≤ N_{m+1}` (using `blockStart m ≤ m·10^m`) — the
  quantitative heart; `δ = 1` in Roth, with room to spare (the true exponent tends to Amou's `10`).
* Irrationality is *not* imported: if `C = q` then `|q − p_m/q_m| ≥ 1/(q.den·champDen m)` because
  `(q − p_m/q_m)·q.den·champDen m` is a nonzero integer; taking `m = q.den` contradicts the
  upper bound.  Roth needs `Irrational`, so this had to be proved first.
* `champApprox` is injective (a repeat would force `4/5 ≤ 1/5`), so `Set.range champApprox` is
  an infinite subset of Roth's finite exceptional set.

Normality of `C₁₀` belongs in `normal-numbers`.

Frozen: the statements below, every earlier name, all of `Literature/`.
-/
import LeanFormalizations.Literature.Diophantine
import LeanFormalizations.NumberTheory.Diophantine.StephanEdges

namespace LeanFormalizations.Champernowne

open LeanFormalizations.Literature

/-- Total number of decimal digits of `1, 2, …, n`. -/
def digitsUpTo (n : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 n, (Nat.digits 10 m).length

/-- **Champernowne's constant** `0.123456789101112…`: the integer `n` is written so that its
last digit is decimal place `digitsUpTo n`. -/
noncomputable def champernowne : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) / 10 ^ digitsUpTo (n + 1)


/-! ## Leaf 1: the digit-counting function `digitsUpTo` -/

lemma digitsUpTo_succ (n : ℕ) :
    digitsUpTo (n + 1) = digitsUpTo n + (Nat.digits 10 (n + 1)).length := by
  unfold digitsUpTo
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- A number with `10 ^ m ≤ n < 10 ^ (m+1)` has exactly `m + 1` decimal digits. -/
lemma digits_len_of_mem_block {m n : ℕ} (h₁ : 10 ^ m ≤ n) (h₂ : n < 10 ^ (m + 1)) :
    (Nat.digits 10 n).length = m + 1 := by
  have hp : 0 < 10 ^ m := pow_pos (by norm_num) m
  have hn : n ≠ 0 := by omega
  rw [Nat.length_digits 10 n (by norm_num) hn, Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]

/-- `N m` = number of decimal digits used by all of `1, 2, …, 10 ^ m − 1`. -/
abbrev blockStart (m : ℕ) : ℕ := digitsUpTo (10 ^ m - 1)

/-- Inside the block of `(m+1)`-digit numbers, `digitsUpTo` is arithmetic with step `m + 1`. -/
lemma digitsUpTo_block (m : ℕ) : ∀ j : ℕ, j < 9 * 10 ^ m →
    digitsUpTo (10 ^ m + j) = blockStart m + (m + 1) * (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 : (1:ℕ) ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have : 10 ^ m + 0 = (10 ^ m - 1) + 1 := by omega
    rw [this, digitsUpTo_succ]
    have : (10 ^ m - 1) + 1 = 10 ^ m := by omega
    rw [this, digits_len_of_mem_block (le_refl _) (by
      have : (10:ℕ) ^ m * 1 < 10 ^ m * 10 := by
        have := Nat.one_le_pow m 10 (by norm_num); omega
      simpa [pow_succ] using this)]
    ring
  | succ j ih =>
    intro hj
    have hj' : j < 9 * 10 ^ m := by omega
    have heq : 10 ^ m + (j + 1) = (10 ^ m + j) + 1 := by ring
    rw [heq, digitsUpTo_succ, ih hj']
    have hlen : (Nat.digits 10 (10 ^ m + j + 1)).length = m + 1 := by
      refine digits_len_of_mem_block (by omega) ?_
      have : (10:ℕ) ^ (m+1) = 10 ^ m * 10 := by ring
      omega
    rw [hlen]; ring


lemma blockStart_succ (m : ℕ) :
    blockStart (m + 1) = blockStart m + (m + 1) * (9 * 10 ^ m) := by
  have h1 : (1:ℕ) ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h : (10:ℕ) ^ (m + 1) - 1 = 10 ^ m + (9 * 10 ^ m - 1) := by
    have : (10:ℕ) ^ (m + 1) = 10 ^ m * 10 := by ring
    omega
  rw [show blockStart (m+1) = digitsUpTo (10 ^ (m+1) - 1) from rfl, h,
    digitsUpTo_block m (9 * 10 ^ m - 1) (by omega)]
  congr 2
  omega

/-! ## Leaf 2: term bounds, summability, tail estimates -/

/-- The `n`-th summand of Champernowne's constant. -/
noncomputable def cterm (n : ℕ) : ℝ := (n : ℝ) / 10 ^ digitsUpTo n

lemma champernowne_eq_tsum : champernowne = ∑' n : ℕ, cterm (n + 1) := rfl

lemma one_le_digits_len {n : ℕ} (hn : n ≠ 0) : 1 ≤ (Nat.digits 10 n).length := by
  cases h : Nat.digits 10 n with
  | nil => exact absurd (Nat.digits_eq_nil_iff_eq_zero.mp h) hn
  | cons a l => simp

lemma digitsUpTo_add_le (M : ℕ) : ∀ i : ℕ, digitsUpTo M + i ≤ digitsUpTo (M + i) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have e : M + (i + 1) = M + i + 1 := by omega
    rw [e]
    have := one_le_digits_len (n := M + i + 1) (by omega)
    have h := digitsUpTo_succ (M + i)
    omega

@[simp] lemma digitsUpTo_zero : digitsUpTo 0 = 0 := by simp [digitsUpTo]

lemma le_digitsUpTo (n : ℕ) : n ≤ digitsUpTo n := by
  simpa using digitsUpTo_add_le 0 n

lemma cterm_nonneg (n : ℕ) : 0 ≤ cterm n := by
  unfold cterm; positivity

/-- The key size bound: the `(n+1)`-st term is below `10 ^ (−digitsUpTo n)`. -/
lemma cterm_succ_lt (n : ℕ) : cterm (n + 1) < 1 / 10 ^ digitsUpTo n := by
  have hlt : (n + 1 : ℕ) < 10 ^ (Nat.digits 10 (n + 1)).length :=
    Nat.lt_base_pow_length_digits (by norm_num)
  have hlt' : ((n + 1 : ℕ) : ℝ) < 10 ^ (Nat.digits 10 (n + 1)).length := by
    exact_mod_cast hlt
  unfold cterm
  rw [digitsUpTo_succ, pow_add]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (0:ℝ) < 10 ^ digitsUpTo n := by positivity
  nlinarith [hlt', h1]

lemma summable_cterm : Summable fun n : ℕ => cterm (n + 1) := by
  apply Summable.of_nonneg_of_le (fun n => cterm_nonneg _) (fun n => (cterm_succ_lt n).le)
  have : ∀ n : ℕ, (1:ℝ) / 10 ^ digitsUpTo n ≤ (1/10 : ℝ) ^ n := by
    intro n
    rw [div_pow, one_pow, one_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (le_digitsUpTo n)
  exact Summable.of_nonneg_of_le (fun n => by positivity) this
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Shifted summability: the tail starting at `K + 1`. -/
lemma summable_cterm_shift (K : ℕ) : Summable fun i : ℕ => cterm (K + 1 + i) := by
  exact ((summable_nat_add_iff K).mpr summable_cterm).congr (fun i => by congr 1; omega)

/-- The tail of Champernowne's series past `K`. -/
noncomputable def ctail (K : ℕ) : ℝ := ∑' i : ℕ, cterm (K + 1 + i)

lemma ctail_nonneg (K : ℕ) : 0 ≤ ctail K :=
  tsum_nonneg fun i => cterm_nonneg _

lemma ctail_pos (K : ℕ) : 0 < ctail K := by
  refine lt_of_lt_of_le ?_ ((summable_cterm_shift K).le_tsum 0 (fun i _ => cterm_nonneg _))
  have : cterm (K + 1 + 0) = ((K+1:ℕ):ℝ) / 10 ^ digitsUpTo (K+1+0) := rfl
  rw [this]
  positivity

lemma ctail_le (K : ℕ) : ctail K ≤ (10/9) * (1 / 10 ^ digitsUpTo K) := by
  have hb : ∀ i : ℕ, cterm (K + 1 + i) ≤ (1 / 10 ^ digitsUpTo K) * (1/10 : ℝ) ^ i := by
    intro i
    have h1 : cterm (K + i + 1) < 1 / 10 ^ digitsUpTo (K + i) := cterm_succ_lt _
    have h2 : digitsUpTo K + i ≤ digitsUpTo (K + i) := digitsUpTo_add_le K i
    have h3 : (1:ℝ) / 10 ^ digitsUpTo (K + i) ≤ 1 / 10 ^ (digitsUpTo K + i) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) h2
    have : cterm (K + 1 + i) = cterm (K + i + 1) := by ring_nf
    rw [this]
    calc cterm (K + i + 1) ≤ 1 / 10 ^ (digitsUpTo K + i) := le_trans h1.le h3
      _ = (1 / 10 ^ digitsUpTo K) * (1/10 : ℝ) ^ i := by
          rw [pow_add, div_pow, one_pow]; field_simp
  have hs : Summable fun i : ℕ => (1 / 10 ^ digitsUpTo K : ℝ) * (1/10 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  show (∑' i : ℕ, cterm (K + 1 + i)) ≤ _
  refine le_trans ((summable_cterm_shift K).tsum_le_tsum hb hs) ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show ((1:ℝ) - 1/10)⁻¹ = 10/9 by norm_num]
  ring_nf
  exact le_refl _

lemma ctail_succ (K : ℕ) : ctail K = cterm (K + 1) + ctail (K + 1) := by
  show (∑' i : ℕ, cterm (K + 1 + i)) = _
  rw [(summable_cterm_shift K).tsum_eq_zero_add]
  congr 1
  exact tsum_congr fun i => by congr 1; omega


/-! ## Leaf 3: partial sums are explicit rationals, and the block split -/

/-- The integer formed by writing `1, 2, …, K` in a row. -/
def prefixNum : ℕ → ℕ
  | 0 => 0
  | K + 1 => prefixNum K * 10 ^ (Nat.digits 10 (K + 1)).length + (K + 1)

/-- The partial sum of Champernowne's series. -/
noncomputable def cpartial (K : ℕ) : ℝ := ∑ i ∈ Finset.range K, cterm (i + 1)

lemma cpartial_eq (K : ℕ) : cpartial K = (prefixNum K : ℝ) / 10 ^ digitsUpTo K := by
  induction K with
  | zero => simp [cpartial, prefixNum]
  | succ K ih =>
    rw [cpartial, Finset.sum_range_succ, ← cpartial, ih, prefixNum, digitsUpTo_succ]
    have h1 : (0:ℝ) < 10 ^ digitsUpTo K := by positivity
    have h2 : (0:ℝ) < 10 ^ (Nat.digits 10 (K + 1)).length := by positivity
    unfold cterm
    rw [digitsUpTo_succ]
    push_cast
    rw [pow_add]
    field_simp

lemma champ_split (K : ℕ) : champernowne = cpartial K + ctail K := by
  have h := Summable.sum_add_tsum_nat_add (f := fun n : ℕ => cterm (n + 1)) K summable_cterm
  rw [champernowne_eq_tsum, ← h]
  congr 1
  exact tsum_congr fun i => by congr 1; omega

/-- The `j`-th term of the geometric-arithmetic series continuing the `(m+1)`-digit block. -/
noncomputable def gser (m j : ℕ) : ℝ :=
  ((10 ^ m + j : ℕ) : ℝ) / 10 ^ (blockStart m + (m + 1) * (j + 1))

lemma cterm_eq_gser {m i : ℕ} (hi : i < 9 * 10 ^ m) : cterm (10 ^ m + i) = gser m i := by
  unfold cterm gser
  rw [digitsUpTo_block m i hi]

lemma hasSum_gser (m : ℕ) :
    HasSum (gser m)
      (((10:ℝ) ^ m * (10 ^ (m + 1) - 1) + 1) / (10 ^ blockStart m * (10 ^ (m + 1) - 1) ^ 2)) := by
  set T : ℝ := (10:ℝ) ^ (m + 1) with hTdef
  have hT10 : (10:ℝ) ≤ T := by
    rw [hTdef]; calc (10:ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (m+1) := by apply pow_le_pow_right₀ (by norm_num); omega
  have hT0 : (0:ℝ) < T := by linarith
  have hT1 : T - 1 ≠ 0 := by intro h; linarith [h ▸ (by linarith : (9:ℝ) ≤ T - 1)]
  set y : ℝ := T⁻¹ with hy
  have hy1 : |y| < 1 := by
    rw [hy, abs_of_pos (by positivity)]
    rw [inv_lt_one_iff₀]; right; linarith
  have h1 : HasSum (fun j : ℕ => y ^ j) (1 - y)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hy1
  have h2 : HasSum (fun j : ℕ => (j : ℝ) * y ^ j) (y / (1 - y) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hy1)
  have h3 := ((h1.mul_left ((10:ℝ) ^ m)).add h2).mul_left
    (1 / ((10:ℝ) ^ blockStart m * T))
  have hval : (1 / ((10:ℝ) ^ blockStart m * T)) *
      ((10:ℝ) ^ m * (1 - y)⁻¹ + y / (1 - y) ^ 2) =
      ((10:ℝ) ^ m * (T - 1) + 1) / (10 ^ blockStart m * (T - 1) ^ 2) := by
    rw [hy]
    have h10 : ((10:ℝ) ^ blockStart m) ≠ 0 := by positivity
    field_simp
  rw [hval] at h3
  refine h3.congr_fun fun j => ?_
  have hT0' : T ≠ 0 := ne_of_gt hT0
  have hpow : (10:ℝ) ^ (blockStart m + (m + 1) * (j + 1))
      = 10 ^ blockStart m * T * T ^ j := by
    rw [hTdef, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  unfold gser
  rw [hpow, hy, inv_pow]
  push_cast
  field_simp

lemma summable_gser (m : ℕ) : Summable (gser m) := (hasSum_gser m).summable

/-- The tail of the continued block series past its `9·10^m` genuine terms. -/
noncomputable def gtail (m : ℕ) : ℝ := ∑' j : ℕ, gser m (9 * 10 ^ m + j)

lemma gser_block_sum (m : ℕ) :
    ∑ i ∈ Finset.range (9 * 10 ^ m), gser m i =
      (((10:ℝ) ^ m * (10 ^ (m + 1) - 1) + 1) /
        (10 ^ blockStart m * (10 ^ (m + 1) - 1) ^ 2)) - gtail m := by
  have h := Summable.sum_add_tsum_nat_add (f := gser m) (9 * 10 ^ m) (summable_gser m)
  rw [(hasSum_gser m).tsum_eq] at h
  unfold gtail
  have : (∑' j : ℕ, gser m (9 * 10 ^ m + j)) = ∑' j : ℕ, gser m (j + 9 * 10 ^ m) :=
    tsum_congr fun j => by congr 1; omega
  rw [this]
  linarith


/-! ## Leaf 4: the master identity `C − p_m/q_m = ctail − gtail` -/

lemma ctail_block (m : ℕ) :
    ctail (10 ^ m - 1) =
      (∑ i ∈ Finset.range (9 * 10 ^ m), cterm (10 ^ m + i)) + ctail (10 ^ (m + 1) - 1) := by
  have ha : (1:ℕ) ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hpow : (10:ℕ) ^ (m + 1) = 10 ^ m * 10 := by ring
  have hs : Summable (fun i : ℕ => cterm (10 ^ m + i)) :=
    (summable_cterm_shift (10 ^ m - 1)).congr (fun i => by congr 1; omega)
  have h := Summable.sum_add_tsum_nat_add (f := fun i : ℕ => cterm (10 ^ m + i)) (9 * 10 ^ m) hs
  have e1 : ctail (10 ^ m - 1) = ∑' i : ℕ, cterm (10 ^ m + i) :=
    tsum_congr fun i => by congr 1; omega
  have e2 : ctail (10 ^ (m + 1) - 1) = ∑' i : ℕ, cterm (10 ^ m + (i + 9 * 10 ^ m)) :=
    tsum_congr fun i => by congr 1; omega
  rw [e1, e2, ← h]

lemma champ_sub_approx (m : ℕ) :
    champernowne - (cpartial (10 ^ m - 1) +
        ((10:ℝ) ^ m * (10 ^ (m + 1) - 1) + 1) /
          (10 ^ blockStart m * (10 ^ (m + 1) - 1) ^ 2))
      = ctail (10 ^ (m + 1) - 1) - gtail m := by
  have hblk : ∑ i ∈ Finset.range (9 * 10 ^ m), cterm (10 ^ m + i)
      = ∑ i ∈ Finset.range (9 * 10 ^ m), gser m i :=
    Finset.sum_congr rfl fun i hi => cterm_eq_gser (Finset.mem_range.mp hi)
  have h := champ_split (10 ^ m - 1)
  rw [ctail_block m, hblk, gser_block_sum m] at h
  linarith

/-! ### The approximation as an explicit rational -/

/-- Numerator of the `m`-th block approximation. -/
def champNum (m : ℕ) : ℕ :=
  prefixNum (10 ^ m - 1) * (10 ^ (m + 1) - 1) ^ 2 + 10 ^ m * (10 ^ (m + 1) - 1) + 1

/-- Denominator of the `m`-th block approximation: `10^N · (10^{m+1} − 1)²`. -/
def champDen (m : ℕ) : ℕ := 10 ^ blockStart m * (10 ^ (m + 1) - 1) ^ 2

lemma champDen_pos (m : ℕ) : 0 < champDen m := by
  have h1 : (1:ℕ) ≤ 10 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h9 : (10:ℕ) ^ (m + 1) = 10 ^ m * 10 := by ring
  have ha : (1:ℕ) ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have : 0 < 10 ^ (m + 1) - 1 := by omega
  unfold champDen
  positivity

/-- The `m`-th block approximation to Champernowne's constant. -/
noncomputable def champApprox (m : ℕ) : ℚ := (champNum m : ℚ) / (champDen m : ℚ)

lemma champApprox_cast (m : ℕ) :
    ((champApprox m : ℚ) : ℝ) = cpartial (10 ^ m - 1) +
      ((10:ℝ) ^ m * (10 ^ (m + 1) - 1) + 1) /
        (10 ^ blockStart m * (10 ^ (m + 1) - 1) ^ 2) := by
  have h1 : (1:ℕ) ≤ 10 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hA : ((10:ℝ) ^ (m + 1) - 1) ≠ 0 := by
    have : (10:ℝ) ≤ 10 ^ (m + 1) := by
      calc (10:ℝ) = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (m + 1) := by apply pow_le_pow_right₀ (by norm_num); omega
    intro h; linarith
  have hB : ((10:ℝ) ^ blockStart m) ≠ 0 := by positivity
  rw [cpartial_eq]
  unfold champApprox champNum champDen
  push_cast [Nat.cast_sub h1]
  rw [show digitsUpTo (10 ^ m - 1) = blockStart m from rfl]
  field_simp
  ring

/-- The denominator of the reduced rational divides the explicit `champDen`. -/
lemma champApprox_den_dvd (m : ℕ) : (champApprox m).den ∣ champDen m := by
  have h := Rat.den_dvd (champNum m : ℤ) (champDen m : ℤ)
  have e : ((champNum m : ℤ) : ℚ) / ((champDen m : ℤ) : ℚ) = champApprox m := by
    unfold champApprox; push_cast; ring
  rw [Rat.divInt_eq_div, e] at h
  exact_mod_cast h


/-! ## Leaf 5: numeric bounds on the two tails -/

lemma gser_nonneg (m j : ℕ) : 0 ≤ gser m j := by unfold gser; positivity

lemma summable_gtail (m : ℕ) : Summable fun j : ℕ => gser m (9 * 10 ^ m + j) :=
  ((summable_nat_add_iff (9 * 10 ^ m)).mpr (summable_gser m)).congr
    (fun j => by congr 1; omega)

lemma gser_first (m : ℕ) : gser m (9 * 10 ^ m) = 1 / 10 ^ blockStart (m + 1) := by
  have hnum : (10:ℕ) ^ m + 9 * 10 ^ m = 10 ^ (m + 1) := by ring
  have hexp : blockStart m + (m + 1) * (9 * 10 ^ m + 1) = blockStart (m + 1) + (m + 1) := by
    rw [blockStart_succ]; ring
  unfold gser
  rw [hnum, hexp, pow_add]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma gtail_ge (m : ℕ) : 1 / 10 ^ blockStart (m + 1) ≤ gtail m := by
  have h := (summable_gtail m).le_tsum 0 (fun j _ => gser_nonneg _ _)
  rw [← gser_first m]
  simpa [gtail] using h

/-- `∑' j, (j+1) r^j = (1−r)⁻²` for `0 ≤ r < 1`; the instance we need is `r = 1/10`. -/
lemma tsum_succ_mul_geometric_tenth :
    ∑' j : ℕ, ((j : ℝ) + 1) * (1/10 : ℝ) ^ j = 100 / 81 := by
  have h1 : HasSum (fun j : ℕ => (1/10 : ℝ) ^ j) (1 - 1/10)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : HasSum (fun j : ℕ => (j : ℝ) * (1/10 : ℝ) ^ j) ((1/10 : ℝ) / (1 - 1/10) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs]; norm_num)
  have h3 := h2.add h1
  have : ((1/10 : ℝ) / (1 - 1/10) ^ 2 + (1 - 1/10)⁻¹) = 100 / 81 := by norm_num
  rw [this] at h3
  exact (h3.congr_fun fun j => by ring).tsum_eq

lemma gtail_le (m : ℕ) : gtail m ≤ 2 * (1 / 10 ^ blockStart (m + 1)) := by
  have hT : (10:ℝ) ≤ 10 ^ (m + 1) := by
    calc (10:ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (m + 1) := by apply pow_le_pow_right₀ (by norm_num); omega
  have key : ∀ j : ℕ, gser m (9 * 10 ^ m + j) ≤
      (1 / 10 ^ blockStart (m + 1)) * (((j : ℝ) + 1) * (1/10 : ℝ) ^ j) := by
    intro j
    have hnum : (10:ℕ) ^ m + (9 * 10 ^ m + j) = 10 ^ (m + 1) + j := by ring
    have hexp : blockStart m + (m + 1) * (9 * 10 ^ m + j + 1)
        = blockStart (m + 1) + (m + 1) + (m + 1) * j := by rw [blockStart_succ]; ring
    have hc : (((10 ^ (m + 1) + j : ℕ)) : ℝ) = (10:ℝ) ^ (m + 1) + (j : ℝ) := by push_cast; ring
    have hden : (10:ℝ) ^ (blockStart (m + 1) + (m + 1) + (m + 1) * j)
        = 10 ^ blockStart (m + 1) * 10 ^ (m + 1) * ((10:ℝ) ^ (m + 1)) ^ j := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    unfold gser
    rw [hnum, hexp, hc, hden]
    set X : ℝ := (10:ℝ) ^ (m + 1) with hXdef
    set P : ℝ := (10:ℝ) ^ blockStart (m + 1) with hPdef
    have hX : (10:ℝ) ≤ X := hT
    have hP : (0:ℝ) < P := by rw [hPdef]; positivity
    have hj : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hXj : (0:ℝ) < X ^ j := by positivity
    have hZ : (0:ℝ) < (10:ℝ) ^ j := by positivity
    have hZY : (10:ℝ) ^ j ≤ X ^ j := pow_le_pow_left₀ (by norm_num) hX j
    have hR : (1 / P) * (((j : ℝ) + 1) * (1/10 : ℝ) ^ j) = ((j : ℝ) + 1) / (P * 10 ^ j) := by
      rw [div_pow, one_pow]; field_simp
    rw [hR, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (X + (j : ℝ)) * (P * 10 ^ j) ≤ (((j : ℝ) + 1) * X) * (P * 10 ^ j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [hX, hj]
      _ ≤ (((j : ℝ) + 1) * X) * (P * X ^ j) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hZY hP.le
      _ = ((j : ℝ) + 1) * (P * X * X ^ j) := by ring
  have hs : Summable fun j : ℕ =>
      (1 / 10 ^ blockStart (m + 1) : ℝ) * (((j : ℝ) + 1) * (1/10 : ℝ) ^ j) := by
    have h1 : Summable (fun j : ℕ => (j : ℝ) * (1/10 : ℝ) ^ j) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/10:ℝ))
        (by rw [Real.norm_eq_abs]; norm_num)).summable
    have h2 : Summable (fun j : ℕ => (1/10 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((h1.add h2).congr (fun j => by ring)).mul_left _
  have hle := (summable_gtail m).tsum_le_tsum key hs
  rw [tsum_mul_left, tsum_succ_mul_geometric_tenth] at hle
  have hB : (0:ℝ) < 1 / 10 ^ blockStart (m + 1) := by positivity
  calc gtail m ≤ 1 / 10 ^ blockStart (m + 1) * (100 / 81) := hle
    _ ≤ 2 * (1 / 10 ^ blockStart (m + 1)) := by linarith

lemma digitsUpTo_pow (m : ℕ) : digitsUpTo (10 ^ (m + 1)) = blockStart (m + 1) + (m + 2) := by
  have h := digitsUpTo_block (m + 1) 0 (by positivity)
  simpa using h

lemma ctail_block_le (m : ℕ) :
    ctail (10 ^ (m + 1) - 1) ≤ (1/5) * (1 / 10 ^ blockStart (m + 1)) := by
  have h1 : (1:ℕ) ≤ 10 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hK : 10 ^ (m + 1) - 1 + 1 = 10 ^ (m + 1) := by omega
  have hsucc := ctail_succ (10 ^ (m + 1) - 1)
  rw [hK] at hsucc
  have hterm : cterm (10 ^ (m + 1)) = (1/10) * (1 / 10 ^ blockStart (m + 1)) := by
    unfold cterm
    rw [digitsUpTo_pow m]
    have hc : (((10:ℕ) ^ (m + 1) : ℕ) : ℝ) = (10:ℝ) ^ (m + 1) := by push_cast; ring
    rw [hc, show blockStart (m + 1) + (m + 2) = blockStart (m + 1) + 1 + (m + 1) by omega,
      pow_add, pow_add]
    have hb : (0:ℝ) < 10 ^ blockStart (m + 1) := by positivity
    have hx : (0:ℝ) < (10:ℝ) ^ (m + 1) := by positivity
    field_simp
    ring
  have htail : ctail (10 ^ (m + 1)) ≤ (10/9) * (1 / 10 ^ digitsUpTo (10 ^ (m + 1))) :=
    ctail_le _
  have hmono : (1:ℝ) / 10 ^ digitsUpTo (10 ^ (m + 1)) ≤
      (1/100) * (1 / 10 ^ blockStart (m + 1)) := by
    rw [digitsUpTo_pow m, show blockStart (m + 1) + (m + 2) = blockStart (m + 1) + 2 + m by omega,
      pow_add, pow_add]
    have hb : (0:ℝ) < 10 ^ blockStart (m + 1) := by positivity
    have e : (1:ℝ) / (10 ^ blockStart (m + 1) * 10 ^ 2 * 10 ^ m)
        = (1/100) * (1 / 10 ^ blockStart (m + 1)) * (1 / 10 ^ m) := by
      field_simp; ring
    rw [e]
    have h10 : (1:ℝ) / 10 ^ m ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    nlinarith [h10, (by positivity : (0:ℝ) < (1/100 : ℝ) * (1 / 10 ^ blockStart (m + 1)))]
  have hbpos : (0:ℝ) < 1 / 10 ^ blockStart (m + 1) := by positivity
  rw [hsucc, hterm]
  linarith [htail, hmono, hbpos]


/-! ## Leaf 6: putting the approximation quality together -/

lemma blockStart_le (m : ℕ) : blockStart m ≤ m * 10 ^ m := by
  induction m with
  | zero => show digitsUpTo (10 ^ 0 - 1) ≤ 0 * 10 ^ 0; norm_num
  | succ m ih =>
    rw [blockStart_succ]
    have : (10:ℕ) ^ (m + 1) = 10 * 10 ^ m := by ring
    nlinarith [ih, Nat.one_le_pow m 10 (by norm_num : 0 < 10)]

lemma blockStart_strictMono : StrictMono fun m => blockStart (m + 1) := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [blockStart_succ (m + 1)]
  have h : 0 < (m + 2) * (9 * 10 ^ (m + 1)) := by positivity
  exact Nat.lt_add_of_pos_right h

/-- Error bounds for the `m`-th block approximation: it is off by roughly `10^{-N_{m+1}}`. -/
lemma champ_err (m : ℕ) :
    (4/5) * (1 / 10 ^ blockStart (m + 1)) ≤ |champernowne - (champApprox m : ℝ)| ∧
      |champernowne - (champApprox m : ℝ)| ≤ 2 * (1 / 10 ^ blockStart (m + 1)) := by
  have hid : champernowne - (champApprox m : ℝ) = ctail (10 ^ (m + 1) - 1) - gtail m := by
    rw [champApprox_cast]; exact champ_sub_approx m
  have h1 := gtail_ge m
  have h2 := gtail_le m
  have h3 := ctail_block_le m
  have h4 := ctail_nonneg (10 ^ (m + 1) - 1)
  have hb : (0:ℝ) < 1 / 10 ^ blockStart (m + 1) := by positivity
  rw [hid, abs_of_nonpos (by linarith)]
  constructor <;> linarith

lemma champDen_le (m : ℕ) : champDen m ≤ 10 ^ (blockStart m + 2 * m + 2) := by
  have h1 : (10:ℕ) ^ (m + 1) - 1 ≤ 10 ^ (m + 1) := Nat.sub_le _ _
  have h2 : ((10:ℕ) ^ (m + 1) - 1) ^ 2 ≤ (10 ^ (m + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
  calc champDen m ≤ 10 ^ blockStart m * (10 ^ (m + 1)) ^ 2 := by
        unfold champDen; exact Nat.mul_le_mul_left _ h2
    _ = 10 ^ (blockStart m + 2 * m + 2) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- The quantitative heart: the approximation exponent exceeds `3`. -/
lemma champ_exponent (m : ℕ) : 3 * (blockStart m + 2 * m + 2) + 1 ≤ blockStart (m + 1) := by
  rw [blockStart_succ]
  have hb := blockStart_le m
  have hp : (1:ℕ) ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  nlinarith [hb, hp]

lemma champApprox_injective : Function.Injective champApprox := by
  have key : ∀ m m' : ℕ, m < m' → champApprox m ≠ champApprox m' := by
    intro m m' hlt heq
    have h1 := (champ_err m).1
    have h2 := (champ_err m').2
    have hmono : blockStart (m + 1) + 1 ≤ blockStart (m' + 1) :=
      blockStart_strictMono hlt
    have hpow : (10:ℝ) ^ (blockStart (m + 1) + 1) ≤ 10 ^ blockStart (m' + 1) :=
      pow_le_pow_right₀ (by norm_num) hmono
    have hb : (0:ℝ) < 10 ^ blockStart (m + 1) := by positivity
    have hb' : (0:ℝ) < 10 ^ blockStart (m' + 1) := by positivity
    rw [heq] at h1
    have hstep : (1:ℝ) / 10 ^ blockStart (m' + 1) ≤ (1/10) * (1 / 10 ^ blockStart (m + 1)) := by
      rw [pow_succ] at hpow
      rw [div_le_iff₀ hb']
      have : (1:ℝ)/10 * (1 / 10 ^ blockStart (m+1)) * 10 ^ blockStart (m' + 1)
          ≥ 1/10 * (1 / 10 ^ blockStart (m+1)) * (10 ^ blockStart (m+1) * 10) := by
        apply mul_le_mul_of_nonneg_left hpow (by positivity)
      have he : (1:ℝ)/10 * (1 / 10 ^ blockStart (m+1)) * (10 ^ blockStart (m+1) * 10) = 1 := by
        field_simp
      linarith [this, he]
    have hbp : (0:ℝ) < 1 / 10 ^ blockStart (m + 1) := by positivity
    linarith
  intro m m' h
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd h (key m m' hlt)
  · exact heq
  · exact absurd h.symm (key m' m hgt)


/-! ## Leaf 7: irrationality -/

lemma champApprox_mul_den (m : ℕ) : champApprox m * (champDen m : ℚ) = (champNum m : ℚ) := by
  have h : ((champDen m : ℚ)) ≠ 0 := by
    have := champDen_pos m; positivity
  unfold champApprox
  field_simp

/-- A nonzero rational distance to `champApprox m` is at least `1/(q.den · champDen m)`. -/
lemma rat_approx_lower (q : ℚ) (m : ℕ) (h : q ≠ champApprox m) :
    (1 : ℚ) / ((q.den : ℚ) * (champDen m : ℚ)) ≤ |q - champApprox m| := by
  have hqd : (0:ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hDd : (0:ℚ) < (champDen m : ℚ) := by exact_mod_cast champDen_pos m
  set z : ℤ := q.num * (champDen m : ℤ) - (champNum m : ℤ) * (q.den : ℤ) with hzdef
  have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
    exact (Rat.mul_den_eq_num q).symm
  have hz : (q - champApprox m) * ((q.den : ℚ) * (champDen m : ℚ)) = (z : ℚ) := by
    rw [hzdef]
    push_cast
    rw [hq]
    linear_combination (-(q.den : ℚ)) * champApprox_mul_den m
  have hne : (z : ℚ) ≠ 0 := by
    rw [← hz]
    exact mul_ne_zero (sub_ne_zero.mpr h) (by positivity)
  have hz1 : (1:ℚ) ≤ |(z:ℚ)| := by
    have hz0 : z ≠ 0 := by exact_mod_cast hne
    have h1 : (1:ℤ) ≤ |z| := Int.one_le_abs (by omega)
    have hcast : ((|z| : ℤ) : ℚ) = |(z:ℚ)| := by push_cast; ring
    rw [← hcast]; exact_mod_cast h1
  rw [div_le_iff₀ (mul_pos hqd hDd)]
  calc (1:ℚ) ≤ |(z:ℚ)| := hz1
    _ = |q - champApprox m| * ((q.den : ℚ) * (champDen m : ℚ)) := by
        rw [← hz, abs_mul, abs_of_pos (mul_pos hqd hDd)]

lemma two_mul_lt_pow (d : ℕ) : 2 * d < 10 ^ (4 * d + 5) := by
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h2 : (2:ℕ) ^ d ≤ 10 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have h3 : (10:ℕ) ^ d ≤ 10 ^ (4 * d + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (10:ℕ) ^ (4 * d + 5) = 10 * 10 ^ (4 * d + 4) := by ring
  omega

theorem irrational_champernowne : Irrational champernowne := by
  rintro ⟨q, hq⟩
  set m := q.den with hm
  have hne : q ≠ champApprox m := by
    intro hcon
    have h1 := (champ_err m).1
    have : (0:ℝ) < 4 / 5 * (1 / 10 ^ blockStart (m + 1)) := by positivity
    rw [← hq, hcon, sub_self, abs_zero] at h1
    have hp : (0:ℝ) < 4 / 5 * (1 / 10 ^ blockStart (m + 1)) := by positivity
    linarith
  have hlow := rat_approx_lower q m hne
  have hlowR : (1 : ℝ) / ((q.den : ℝ) * (champDen m : ℝ)) ≤
      |champernowne - (champApprox m : ℝ)| := by
    rw [← hq]
    have := (Rat.cast_le (K := ℝ)).mpr hlow
    push_cast at this
    exact this
  have hup := (champ_err m).2
  have hqd : (0:ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hDd : (0:ℝ) < (champDen m : ℝ) := by exact_mod_cast champDen_pos m
  have hbs : (0:ℝ) < 10 ^ blockStart (m + 1) := by positivity
  -- 10^{N_{m+1}} ≤ 2 · q.den · champDen m
  have hkey : (10:ℝ) ^ blockStart (m + 1) ≤ 2 * ((q.den : ℝ) * (champDen m : ℝ)) := by
    have h := le_trans hlowR hup
    rw [div_le_iff₀ (mul_pos hqd hDd)] at h
    have e : 2 * (1 / (10:ℝ) ^ blockStart (m + 1)) * ((q.den : ℝ) * (champDen m : ℝ))
        = (2 * ((q.den : ℝ) * (champDen m : ℝ))) / 10 ^ blockStart (m + 1) := by
      field_simp
    rw [e, le_div_iff₀ hbs] at h
    linarith
  -- and champDen m ≤ 10^E with 3E+1 ≤ N_{m+1}
  set E := blockStart m + 2 * m + 2 with hE
  have hDen : (champDen m : ℝ) ≤ (10:ℝ) ^ E := by exact_mod_cast champDen_le m
  have hexp := champ_exponent m
  have hpow : (10:ℝ) ^ (3 * E + 1) ≤ 10 ^ blockStart (m + 1) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hE0 : (0:ℝ) < (10:ℝ) ^ E := by positivity
  have hsplit : (10:ℝ) ^ (3 * E + 1) = 10 ^ (2 * E + 1) * 10 ^ E := by
    rw [← pow_add]; ring_nf
  have hfinal : (10:ℝ) ^ (2 * E + 1) ≤ 2 * (q.den : ℝ) := by
    have h := le_trans hpow hkey
    rw [hsplit] at h
    have h2 : (10:ℝ) ^ (2 * E + 1) * 10 ^ E ≤ 2 * (q.den : ℝ) * 10 ^ E := by
      refine le_trans h ?_
      nlinarith [hDen, hqd]
    exact le_of_mul_le_mul_right h2 hE0
  -- but E ≥ 2m+2 = 2 q.den + 2, so 2E+1 ≥ 4 q.den + 5, and 10^(4d+5) > 2d
  have hEge : 4 * q.den + 5 ≤ 2 * E + 1 := by rw [hE, hm]; omega
  have hmono : (10:ℝ) ^ (4 * q.den + 5) ≤ 10 ^ (2 * E + 1) :=
    pow_le_pow_right₀ (by norm_num) hEge
  have hnat : (2 * q.den : ℝ) < (10:ℝ) ^ (4 * q.den + 5) := by
    have := two_mul_lt_pow q.den
    exact_mod_cast this
  linarith

/-- Sanity anchor for the definition: the first eleven digits are `12345678910`. -/
theorem champernowne_prefix :
    ⌊champernowne * 10 ^ 11⌋ = 12345678910 := by
  have hd10 : digitsUpTo 10 = 11 := by decide
  have hd11 : digitsUpTo 11 = 13 := by decide
  have hp10 : prefixNum 10 = 12345678910 := by decide
  have hpart : cpartial 10 = 12345678910 / (10:ℝ) ^ 11 := by
    rw [cpartial_eq, hd10, hp10]; norm_num
  have hterm : cterm 11 = 11 / (10:ℝ) ^ 13 := by
    unfold cterm; rw [hd11]; norm_num
  have htail11 : ctail 11 ≤ (10/9) * (1 / (10:ℝ) ^ 13) := by
    have := ctail_le 11; rwa [hd11] at this
  have hsucc : ctail 10 = cterm 11 + ctail 11 := ctail_succ 10
  have hpos : 0 < ctail 10 := ctail_pos 10
  have hlt : ctail 10 < 1 / (10:ℝ) ^ 11 := by
    rw [hsucc, hterm]
    have : (10/9 : ℝ) * (1 / (10:ℝ) ^ 13) = 10 / (9 * 10 ^ 13) := by ring
    norm_num at htail11 ⊢
    linarith
  have hsplit := champ_split 10
  rw [hpart] at hsplit
  have hb : (0:ℝ) < (10:ℝ) ^ 11 := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · rw [hsplit]
    push_cast
    nlinarith [hpos, hb]
  · rw [hsplit]
    push_cast
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hb)]
    have : ctail 10 * (10:ℝ) ^ 11 < 1 := by
      rw [← lt_div_iff₀ hb] at *
      linarith [hlt]
    linarith

/-- **Mahler (1937)**: Champernowne's constant is transcendental, from Roth's theorem. -/
theorem transcendental_champernowne (hR : Roth1955) : Transcendental ℚ champernowne := by
  intro halg
  have hfin := hR champernowne halg irrational_champernowne 1 one_pos
  have hsub : Set.range champApprox ⊆
      {r : ℚ | |champernowne - (r:ℝ)| < 1 / (r.den : ℝ) ^ (2 + (1:ℝ))} := by
    rintro r ⟨m, rfl⟩
    set E := blockStart m + 2 * m + 2 with hE
    have hd1 : (1:ℕ) ≤ (champApprox m).den := (champApprox m).pos
    have hdle : (champApprox m).den ≤ 10 ^ E :=
      le_trans (Nat.le_of_dvd (champDen_pos m) (champApprox_den_dvd m)) (champDen_le m)
    have hdR : ((champApprox m).den : ℝ) ≤ (10:ℝ) ^ E := by exact_mod_cast hdle
    have hd0 : (0:ℝ) < ((champApprox m).den : ℝ) := by exact_mod_cast (champApprox m).pos
    -- rewrite the rpow as a natural power
    have hrpow : ((champApprox m).den : ℝ) ^ (2 + (1:ℝ)) = ((champApprox m).den : ℝ) ^ (3:ℕ) := by
      rw [show (2 + (1:ℝ)) = ((3:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcube : ((champApprox m).den : ℝ) ^ (3:ℕ) ≤ ((10:ℝ) ^ E) ^ (3:ℕ) :=
      pow_le_pow_left₀ hd0.le hdR 3
    have hE3 : ((10:ℝ) ^ E) ^ (3:ℕ) = (10:ℝ) ^ (3 * E) := by rw [← pow_mul]; ring_nf
    have hEpos : (0:ℝ) < (10:ℝ) ^ (3 * E) := by positivity
    have hup := (champ_err m).2
    have hexp := champ_exponent m
    have hpow : (10:ℝ) ^ (3 * E + 1) ≤ 10 ^ blockStart (m + 1) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hbs : (0:ℝ) < (10:ℝ) ^ blockStart (m + 1) := by positivity
    have hsucc : (10:ℝ) ^ (3 * E + 1) = 10 * 10 ^ (3 * E) := by rw [pow_succ]; ring
    -- |C − r| ≤ 2/10^{N} ≤ 2/(10·10^{3E}) < 1/10^{3E} ≤ 1/den^3
    have hstep : |champernowne - (champApprox m : ℝ)| < 1 / (10:ℝ) ^ (3 * E) := by
      refine lt_of_le_of_lt hup ?_
      rw [show (2:ℝ) * (1 / 10 ^ blockStart (m + 1))
            = 2 / 10 ^ blockStart (m + 1) by ring,
        div_lt_div_iff₀ hbs hEpos]
      nlinarith [hpow, hsucc, hEpos, hbs]
    show |champernowne - (champApprox m : ℝ)| < 1 / ((champApprox m).den : ℝ) ^ (2 + (1:ℝ))
    refine lt_of_lt_of_le hstep ?_
    rw [hrpow, ← hE3]
    exact one_div_le_one_div_of_le (by positivity) hcube
  exact (Set.infinite_range_of_injective champApprox_injective) (hfin.subset hsub)

/-- The same, from Stephan's machine-checked Ridout theorem (`roth1955_of_stephan`). -/
theorem transcendental_champernowne_of_stephan (h : Stephan2026Ridout) :
    Transcendental ℚ champernowne :=
  transcendental_champernowne (Diophantine.roth1955_of_stephan h)

end LeanFormalizations.Champernowne
