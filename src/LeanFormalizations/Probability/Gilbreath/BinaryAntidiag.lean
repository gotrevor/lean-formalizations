/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Probability.Gilbreath.UnitLinearSpikeEscape
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset

/-!
# The binary antidiagonal transform

On a finite binary input interval, the corresponding antidiagonal entries are
an invertible triangular transform of the input bits.  Consequently their
total mass has exactly the binomial fiber counts `n.choose r`.

This is a deterministic finite statement.  In the intended threshold
application, conditioning on the old prefix leaves the bits in a disjoint
fresh interval uniformly distributed, so the theorem identifies the exact
conditional law without invoking i.i.d. reflection or exchangeability.
-/

namespace LeanFormalizations.Gilbreath

/-- Read a finite bit vector as a natural-valued sequence, padded by zero. -/
def finBitAt {n : ℕ} (b : Fin n → Fin 2) (j : ℕ) : ℕ :=
  if h : j < n then (b ⟨j, h⟩).val else 0

theorem finBitAt_lt_two {n : ℕ} (b : Fin n → Fin 2) (j : ℕ) :
    finBitAt b j < 2 := by
  unfold finBitAt
  split
  · exact (b _).isLt
  · omega

/-- Starting from one binary value, fold a binary vector by successive
absolute differences. -/
def binaryFoldVec (n : ℕ) (p : Fin 2) (b : Fin n → Fin 2) : Fin (n + 1) → Fin 2 :=
  fun i ↦ ⟨foldDistance (finBitAt b) p.val i.val, by
    apply lt_of_le_of_lt (foldDistance_le_of_prefix (finBitAt b) 1 p.val i.val
      (by omega) (fun j _ ↦ by
        have h := finBitAt_lt_two b j
        omega))
    omega⟩

@[simp] theorem binaryFoldVec_zero (n : ℕ) (p : Fin 2) (b : Fin n → Fin 2) :
    binaryFoldVec n p b 0 = p := by
  apply Fin.ext
  rfl

theorem binaryFoldVec_succ (n : ℕ) (p : Fin 2) (b : Fin n → Fin 2) (i : Fin n) :
    (binaryFoldVec n p b i.succ).val =
      Nat.dist (b i).val (binaryFoldVec n p b i.castSucc).val := by
  simp only [binaryFoldVec]
  rw [show i.succ.val = i.val + 1 by rfl, foldDistance]
  rw [show finBitAt b i.val = (b i).val by simp [finBitAt, i.isLt]]
  rfl

/-- Recover the initial bit and the successive absolute differences of a
binary vector. -/
def binaryUnfoldVec (n : ℕ) (y : Fin (n + 1) → Fin 2) :
    Fin 2 × (Fin n → Fin 2) :=
  (y 0, fun i ↦ ⟨Nat.dist (y i.castSucc).val (y i.succ).val, by
    have h₀ := (y i.castSucc).isLt
    have h₁ := (y i.succ).isLt
    simp only [Nat.dist]
    omega⟩)

theorem binaryUnfoldVec_fold (n : ℕ) (x : Fin 2 × (Fin n → Fin 2)) :
    binaryUnfoldVec n (binaryFoldVec n x.1 x.2) = x := by
  apply Prod.ext
  · simp [binaryUnfoldVec]
  · funext i
    apply Fin.ext
    simp only [binaryUnfoldVec, binaryFoldVec_succ]
    have hb := (x.2 i).isLt
    have hy := (binaryFoldVec n x.1 x.2 i.castSucc).isLt
    simp only [Nat.dist]
    omega

theorem binaryFoldVec_unfold (n : ℕ) (y : Fin (n + 1) → Fin 2) :
    binaryFoldVec n (binaryUnfoldVec n y).1 (binaryUnfoldVec n y).2 = y := by
  funext i
  induction i using Fin.induction with
  | zero => simp [binaryUnfoldVec]
  | succ i ih =>
      apply Fin.ext
      rw [binaryFoldVec_succ]
      simp only [binaryUnfoldVec]
      rw [show binaryFoldVec n (y 0) (fun i ↦
        ⟨Nat.dist (y i.castSucc).val (y i.succ).val, by
          have h₀ := (y i.castSucc).isLt
          have h₁ := (y i.succ).isLt
          simp only [Nat.dist]
          omega⟩) i.castSucc = y i.castSucc from ih]
      have h₀ := (y i.castSucc).isLt
      have h₁ := (y i.succ).isLt
      simp only [Nat.dist]
      omega

/-- Binary successive absolute differences are invertible once the initial
bit is retained. -/
def binaryFoldEquiv (n : ℕ) :
    (Fin 2 × (Fin n → Fin 2)) ≃ (Fin (n + 1) → Fin 2) where
  toFun x := binaryFoldVec n x.1 x.2
  invFun := binaryUnfoldVec n
  left_inv := binaryUnfoldVec_fold n
  right_inv := binaryFoldVec_unfold n

/-- The triangular map from a reversed binary prefix to all entries of its
arrival antidiagonal. -/
def binaryAntidiagEquiv : (n : ℕ) →
    (Fin n → Fin 2) ≃ (Fin n → Fin 2)
  | 0 => Equiv.refl _
  | n + 1 =>
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).symm |>.trans
        (Equiv.prodCongr (Equiv.refl _) (binaryAntidiagEquiv n)) |>.trans
          (binaryFoldEquiv n)

theorem binaryAntidiagEquiv_succ_apply (n : ℕ) (f : Fin (n + 1) → Fin 2) :
    binaryAntidiagEquiv (n + 1) f =
      binaryFoldVec n (f 0) (binaryAntidiagEquiv n (fun i ↦ f i.succ)) := by
  rfl

/-- Reverse a binary prefix so its newest value comes first. -/
def reversePrefixBits (a : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, a j < 2) :
    Fin n → Fin 2 :=
  fun i ↦ ⟨a (n - 1 - i.val), h _ (by omega)⟩

@[simp] theorem reversePrefixBits_succ_zero (a : ℕ → ℕ) (n : ℕ)
    (h : ∀ j < n + 1, a j < 2) :
    reversePrefixBits a (n + 1) h 0 = ⟨a n, h n (by omega)⟩ := by
  apply Fin.ext
  simp [reversePrefixBits]

theorem reversePrefixBits_succ_tail (a : ℕ → ℕ) (n : ℕ)
    (h : ∀ j < n + 1, a j < 2) :
    (fun i ↦ reversePrefixBits a (n + 1) h i.succ) =
      reversePrefixBits a n (fun j hj ↦ h j (by omega)) := by
  funext i
  apply Fin.ext
  change a (n + 1 - 1 - (i.val + 1)) = a (n - 1 - i.val)
  congr 1
  omega

/-- On a binary prefix, `binaryAntidiagEquiv` is exactly the Gilbreath
antidiagonal transform. -/
theorem binaryAntidiagEquiv_reversePrefixBits (a : ℕ → ℕ) :
    ∀ (n : ℕ) (h : ∀ j < n, a j < 2) (i : Fin n),
      (binaryAntidiagEquiv n (reversePrefixBits a n h) i).val =
        antidiagState a (n - 1) i.val := by
  intro n
  induction n with
  | zero =>
      intro h i
      exact Fin.elim0 i
  | succ n ih =>
      intro h i
      rw [binaryAntidiagEquiv_succ_apply]
      by_cases hn : n = 0
      · subst n
        fin_cases i
        simp [binaryFoldVec, foldDistance, reversePrefixBits, antidiagState]
      · change foldDistance
          (finBitAt (binaryAntidiagEquiv n
            (fun i ↦ reversePrefixBits a (n + 1) h i.succ)))
          (reversePrefixBits a (n + 1) h 0).val i.val =
            antidiagState a n i.val
        rw [reversePrefixBits_succ_tail a n h]
        have hp : (reversePrefixBits a (n + 1) h 0).val = a n := by
          simp
        rw [hp]
        rw [foldDistance_congr _ (antidiagState a (n - 1)) (a n) i.val (by
          intro j hj
          have hjn : j < n := by omega
          rw [show finBitAt (binaryAntidiagEquiv n
              (reversePrefixBits a n (fun j hj ↦ h j (by omega)))) j =
              (binaryAntidiagEquiv n
                (reversePrefixBits a n (fun j hj ↦ h j (by omega))) ⟨j, hjn⟩).val by
            simp [finBitAt, hjn]]
          exact ih (fun j hj ↦ h j (by omega)) ⟨j, hjn⟩)]
        have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        simpa [antidiagState, Nat.sub_add_cancel hnpos] using
          (foldDistance_antidiagState a (n - 1) i.val (by omega))

/-- The positions occupied by ones in a finite bit vector. -/
def bitSupport {n : ℕ} (b : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ b i = 1)

/-- The bit vector with a prescribed finite support. -/
def bitOfSupport {n : ℕ} (s : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i ↦ if i ∈ s then 1 else 0

theorem bitOfSupport_bitSupport {n : ℕ} (b : Fin n → Fin 2) :
    bitOfSupport (bitSupport b) = b := by
  funext i
  apply Fin.ext
  by_cases h : b i = 1
  · simp [bitOfSupport, bitSupport, h]
  · have hz : (b i).val = 0 := by
      have hi := (b i).isLt
      have hn : (b i).val ≠ 1 := by
        intro he
        apply h
        apply Fin.ext
        simpa using he
      omega
    simp [bitOfSupport, bitSupport, h, hz]

theorem bitSupport_bitOfSupport {n : ℕ} (s : Finset (Fin n)) :
    bitSupport (bitOfSupport s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [bitSupport, bitOfSupport, h]

/-- Finite bit vectors are equivalent to subsets of their coordinate set. -/
def bitSupportEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun := bitSupport
  invFun := bitOfSupport
  left_inv := bitOfSupport_bitSupport
  right_inv := bitSupport_bitOfSupport

theorem bitSupport_card {n : ℕ} (b : Fin n → Fin 2) :
    (bitSupport b).card = ∑ i, (b i).val := by
  rw [bitSupport]
  rw [show (∑ i, (b i).val) = ∑ i, if b i = 1 then 1 else 0 by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b i = 1
    · simp [h]
    · have hi := (b i).isLt
      have hz : (b i).val = 0 := by
        have hn : (b i).val ≠ 1 := by
          intro he
          apply h
          apply Fin.ext
          simpa using he
        omega
      simp [h, hz]]
  exact (Finset.sum_boole (fun i : Fin n ↦ b i = 1) Finset.univ).symm

/-- Exactly `n.choose r` bit vectors of length `n` have mass `r`. -/
theorem card_bitVec_mass_eq_choose (n r : ℕ) :
    Fintype.card {b : Fin n → Fin 2 // (∑ i, (b i).val) = r} = n.choose r := by
  let e : {b : Fin n → Fin 2 // (∑ i, (b i).val) = r} ≃
      {s : Finset (Fin n) // s ∈ Finset.powersetCard r Finset.univ} :=
    (bitSupportEquiv n).subtypeEquiv (by
      intro b
      change (∑ i, (b i).val) = r ↔
        bitSupport b ∈ Finset.powersetCard r Finset.univ
      rw [Finset.mem_powersetCard]
      simp only [Finset.subset_univ, true_and]
      rw [bitSupport_card])
  rw [Fintype.card_congr e]
  simp

/-- The mass fibers of the binary antidiagonal transform have exactly the
binomial coefficients. -/
theorem card_binaryAntidiag_mass_eq_choose (n r : ℕ) :
    Fintype.card {b : Fin n → Fin 2 //
      (∑ i, ((binaryAntidiagEquiv n) b i).val) = r} = n.choose r := by
  let e : {b : Fin n → Fin 2 //
      (∑ i, ((binaryAntidiagEquiv n) b i).val) = r} ≃
      {y : Fin n → Fin 2 // (∑ i, (y i).val) = r} :=
    (binaryAntidiagEquiv n).subtypeEquiv (fun _ ↦ Iff.rfl)
  rw [Fintype.card_congr e, card_bitVec_mass_eq_choose]

/-- Reverse a binary interval so its newest value comes first. -/
def reverseIntervalBits (a : ℕ → ℕ) (m n : ℕ)
    (h : ∀ j, m ≤ j → j < m + n → a j < 2) : Fin n → Fin 2 :=
  fun i ↦ ⟨a (m + n - 1 - i.val), h _ (by omega) (by omega)⟩

/-- On any binary input interval, `binaryAntidiagEquiv` is the actual
Gilbreath antidiagonal segment at the interval's right endpoint. -/
theorem binaryAntidiagEquiv_reverseIntervalBits (a : ℕ → ℕ) (m n : ℕ)
    (h : ∀ j, m ≤ j → j < m + n → a j < 2) (i : Fin n) :
    (binaryAntidiagEquiv n (reverseIntervalBits a m n h) i).val =
      antidiagState a (m + n - 1) i.val := by
  let c : ℕ → ℕ := fun j ↦ a (m + j)
  have hc : ∀ j < n, c j < 2 := by
    intro j hj
    exact h (m + j) (by omega) (by omega)
  have he : reverseIntervalBits a m n h = reversePrefixBits c n hc := by
    funext j
    apply Fin.ext
    change a (m + n - 1 - j.val) = a (m + (n - 1 - j.val))
    congr 1
    omega
  rw [he, binaryAntidiagEquiv_reversePrefixBits c n hc i]
  unfold antidiagState
  rw [row_shift_input]
  congr 2
  omega

/-- The finite combinatorial lower-tail statement used by the exact
half-linear route. It asks for a uniform positive fraction of fair bit vectors whose
mass lies at least `B` below one half once `n ≥ 8 B²`.
The theorem `uniformBinaryLowerTail` below proves it with `C = 24`. -/
def UniformBinaryLowerTail : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ B n : ℕ, 8 * B ^ 2 ≤ n →
    2 ^ n ≤ C * Fintype.card {b : Fin n → Fin 2 //
      2 * ((∑ i, (b i).val) + B) ≤ n}

/-! ### A finite Paley--Zygmund estimate -/

/-- A bit as a centered Rademacher sign: zero maps to `1`, one to `-1`. -/
def signedBit (x : Fin 2) : ℤ := 1 - 2 * x.val

@[simp] theorem signedBit_zero : signedBit 0 = 1 := by rfl
@[simp] theorem signedBit_one : signedBit 1 = -1 := by rfl

/-- The centered signed sum of a finite bit vector. -/
def rademacherSum (n : ℕ) (b : Fin n → Fin 2) : ℤ :=
  ∑ i, signedBit (b i)

/-- Complement one bit. -/
def flipBit (x : Fin 2) : Fin 2 :=
  ⟨1 - x.val, by omega⟩

@[simp] theorem flipBit_flipBit (x : Fin 2) : flipBit (flipBit x) = x := by
  apply Fin.ext
  simp only [flipBit]
  omega

/-- Coordinatewise bit complementation. -/
def flipBitsEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun b i := flipBit (b i)
  invFun b i := flipBit (b i)
  left_inv b := by simp
  right_inv b := by simp

@[simp] theorem flipBitsEquiv_apply (n : ℕ) (b : Fin n → Fin 2) (i : Fin n) :
    flipBitsEquiv n b i = flipBit (b i) := rfl

@[simp] theorem signedBit_flipBit (x : Fin 2) : signedBit (flipBit x) = -signedBit x := by
  fin_cases x <;> rfl

@[simp] theorem rademacherSum_flipBitsEquiv (n : ℕ) (b : Fin n → Fin 2) :
    rademacherSum n (flipBitsEquiv n b) = -rademacherSum n b := by
  simp [rademacherSum]

theorem rademacherSum_eq_length_sub_two_mass (n : ℕ) (b : Fin n → Fin 2) :
    rademacherSum n b = (n : ℤ) - 2 * (∑ i, (b i).val) := by
  simp only [rademacherSum, signedBit, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  ring

/-- Record the sign and flip a vector when its Rademacher sum is negative. -/
def rademacherSignEncode (n : ℕ) (b : Fin n → Fin 2) :
    Fin 2 × (Fin n → Fin 2) :=
  if 0 ≤ rademacherSum n b then (0, b) else (1, flipBitsEquiv n b)

theorem rademacherSignEncode_injective (n : ℕ) :
    Function.Injective (rademacherSignEncode n) := by
  intro b c h
  by_cases hb : 0 ≤ rademacherSum n b
  · by_cases hc : 0 ≤ rademacherSum n c
    · simpa [rademacherSignEncode, hb, hc] using congrArg Prod.snd h
    · have : (0 : Fin 2) = 1 := by
        simpa [rademacherSignEncode, hb, hc] using congrArg Prod.fst h
      simp at this
  · by_cases hc : 0 ≤ rademacherSum n c
    · have : (1 : Fin 2) = 0 := by
        simpa [rademacherSignEncode, hb, hc] using congrArg Prod.fst h
      simp at this
    · apply (flipBitsEquiv n).injective
      simpa [rademacherSignEncode, hb, hc] using congrArg Prod.snd h

theorem rademacherSum_cons (n : ℕ) (x : Fin 2) (b : Fin n → Fin 2) :
    rademacherSum (n + 1) (Fin.cons x b) = signedBit x + rademacherSum n b := by
  simp [rademacherSum, Fin.sum_univ_succ]

/-- Split a sum over length-`n+1` bit vectors according to the first bit. -/
theorem sum_rademacher_succ (n : ℕ) (F : ℤ → ℤ) :
    (∑ b : Fin (n + 1) → Fin 2, F (rademacherSum (n + 1) b)) =
      ∑ b : Fin n → Fin 2,
        (F (1 + rademacherSum n b) + F (-1 + rademacherSum n b)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp [rademacherSum_cons, signedBit, Finset.sum_add_distrib]

/-- The exact second moment of the unnormalized Rademacher sum. -/
theorem sum_rademacher_two (n : ℕ) :
    (∑ b : Fin n → Fin 2, rademacherSum n b ^ 2) = n * 2 ^ n := by
  induction n with
  | zero => simp [rademacherSum]
  | succ n ih =>
      rw [sum_rademacher_succ n (fun z ↦ z ^ 2)]
      simp_rw [show ∀ z : ℤ, (1 + z) ^ 2 + (-1 + z) ^ 2 = 2 * z ^ 2 + 2 by
        intro; ring]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [ih]
      ring

/-- The exact fourth moment of the unnormalized Rademacher sum. -/
theorem sum_rademacher_four (n : ℕ) :
    (∑ b : Fin n → Fin 2, rademacherSum n b ^ 4) =
      (3 * n ^ 2 - 2 * n) * 2 ^ n := by
  induction n with
  | zero => simp [rademacherSum]
  | succ n ih =>
      rw [sum_rademacher_succ n (fun z ↦ z ^ 4)]
      simp_rw [show ∀ z : ℤ, (1 + z) ^ 4 + (-1 + z) ^ 4 =
          2 * z ^ 4 + 12 * z ^ 2 + 2 by intro; ring]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp [ih, sum_rademacher_two]
      ring

theorem sum_rademacher_two_real (n : ℕ) :
    (∑ b : Fin n → Fin 2, (rademacherSum n b : ℝ) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n := by
  exact_mod_cast sum_rademacher_two n

theorem sum_rademacher_four_real (n : ℕ) :
    (∑ b : Fin n → Fin 2, (rademacherSum n b : ℝ) ^ 4) =
      (3 * (n : ℝ) ^ 2 - 2 * n) * (2 : ℝ) ^ n := by
  exact_mod_cast sum_rademacher_four n

/-- Bit vectors whose centered squared mass is at least `n/2`. -/
noncomputable def largeRademacherSq (n : ℕ) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter fun b ↦
    (n : ℝ) ≤ 2 * (rademacherSum n b : ℝ) ^ 2

/-- Finite Paley--Zygmund bound: at least one twelfth of all bit vectors have
centered squared mass at least `n/2`. -/
theorem pow_two_le_twelve_mul_card_largeRademacherSq (n : ℕ) :
    2 ^ n ≤ 12 * (largeRademacherSq n).card := by
  by_cases hn : n = 0
  · subst n
    norm_num [largeRademacherSq, rademacherSum]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let y : (Fin n → Fin 2) → ℝ := fun b ↦ (rademacherSum n b : ℝ) ^ 2
  let P : (Fin n → Fin 2) → Prop := fun b ↦ (n : ℝ) ≤ 2 * y b
  let A : Finset (Fin n → Fin 2) := Finset.univ.filter P
  let S : ℝ := ∑ b ∈ A, y b
  have hsmallPoint (b : Fin n → Fin 2) (hb : ¬ P b) : y b ≤ (n : ℝ) / 2 := by
    dsimp only [P] at hb
    have := (not_le.mp hb).le
    linarith
  have hsmall : (∑ b ∈ Finset.univ with ¬ P b, y b) ≤
      (2 : ℝ) ^ n * ((n : ℝ) / 2) := by
    calc
      (∑ b ∈ Finset.univ with ¬ P b, y b) ≤
          ∑ _b ∈ Finset.univ with ¬ P _b, (n : ℝ) / 2 := by
            apply Finset.sum_le_sum
            intro b hb
            exact hsmallPoint b (Finset.mem_filter.mp hb).2
      _ = ((Finset.univ.filter fun b ↦ ¬ P b).card : ℝ) * ((n : ℝ) / 2) := by
            simp
      _ ≤ (2 : ℝ) ^ n * ((n : ℝ) / 2) := by
            gcongr
            calc
              ((Finset.univ.filter fun b ↦ ¬ P b).card : ℝ) ≤
                  (Fintype.card (Fin n → Fin 2) : ℝ) := by
                    exact_mod_cast Finset.card_filter_le Finset.univ (fun b ↦ ¬ P b)
              _ = (2 : ℝ) ^ n := by simp
  have hpartition : S + (∑ b ∈ Finset.univ with ¬ P b, y b) = ∑ b, y b := by
    simpa only [A, S] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ P y)
  have htotal : (∑ b, y b) = (n : ℝ) * (2 : ℝ) ^ n := by
    simpa only [y] using sum_rademacher_two_real n
  have hlower : (n : ℝ) * (2 : ℝ) ^ n / 2 ≤ S := by
    rw [← htotal, ← hpartition]
    linarith
  have hcs : S ^ 2 ≤ (A.card : ℝ) * ∑ b ∈ A, (y b) ^ 2 := by
    simpa only [S] using
      (sq_sum_le_card_mul_sum_sq (s := A) (f := y))
  have hfourthSubset : (∑ b ∈ A, (y b) ^ 2) ≤
      ∑ b : Fin n → Fin 2, (rademacherSum n b : ℝ) ^ 4 := by
    calc
      (∑ b ∈ A, (y b) ^ 2) ≤ ∑ b, (y b) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro b _ _
          positivity
      _ = ∑ b : Fin n → Fin 2, (rademacherSum n b : ℝ) ^ 4 := by
        apply Finset.sum_congr rfl
        intro b _
        dsimp only [y]
        ring
  have hfourth : (∑ b ∈ A, (y b) ^ 2) ≤
      3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    calc
      (∑ b ∈ A, (y b) ^ 2) ≤
          ∑ b : Fin n → Fin 2, (rademacherSum n b : ℝ) ^ 4 := hfourthSubset
      _ = (3 * (n : ℝ) ^ 2 - 2 * n) * (2 : ℝ) ^ n :=
        sum_rademacher_four_real n
      _ ≤ 3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        nlinarith [mul_nonneg hnR.le (show 0 ≤ (2 : ℝ) ^ n by positivity)]
  have hchain : ((n : ℝ) * (2 : ℝ) ^ n / 2) ^ 2 ≤
      (A.card : ℝ) * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
    calc
      ((n : ℝ) * (2 : ℝ) ^ n / 2) ^ 2 ≤ S ^ 2 := by
        gcongr
      _ ≤ (A.card : ℝ) * ∑ b ∈ A, (y b) ^ 2 := hcs
      _ ≤ (A.card : ℝ) * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
        gcongr
  have hcommon : 0 < (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by positivity
  have hscaled : ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) * (2 : ℝ) ^ n ≤
      ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) * (12 * (A.card : ℝ)) := by
    calc
      ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) * (2 : ℝ) ^ n =
          4 * (((n : ℝ) * (2 : ℝ) ^ n / 2) ^ 2) := by ring
      _ ≤ 4 * ((A.card : ℝ) * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n)) := by
        gcongr
      _ = ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) * (12 * (A.card : ℝ)) := by ring
  have hreal : (2 : ℝ) ^ n ≤ 12 * (A.card : ℝ) :=
    le_of_mul_le_mul_left hscaled hcommon
  change 2 ^ n ≤ 12 * A.card
  exact_mod_cast hreal

/-- A vector in the large-square event can be sign-normalized into the
one-sided tail at deficit `B` whenever `n ≥ 8 B²`. -/
theorem two_mul_le_rademacherSignEncode_of_large (B n : ℕ)
    (hscale : 8 * B ^ 2 ≤ n) (b : Fin n → Fin 2)
    (hlarge : b ∈ largeRademacherSq n) :
    (2 * B : ℤ) ≤ rademacherSum n (rademacherSignEncode n b).2 := by
  have hlargeR : (n : ℝ) ≤ 2 * (rademacherSum n b : ℝ) ^ 2 := by
    simpa [largeRademacherSq] using hlarge
  have hscaleR : 8 * (B : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast hscale
  have hsq : (2 * (B : ℝ)) ^ 2 ≤
      (rademacherSum n b : ℝ) ^ 2 := by
    nlinarith
  by_cases hb : 0 ≤ rademacherSum n b
  · have hbR : 0 ≤ (rademacherSum n b : ℝ) := by exact_mod_cast hb
    have hleR : 2 * (B : ℝ) ≤ (rademacherSum n b : ℝ) :=
      (sq_le_sq₀ (by positivity) hbR).mp hsq
    simp [rademacherSignEncode, hb]
    exact_mod_cast hleR
  · have hbR : 0 ≤ -(rademacherSum n b : ℝ) := by
      have hz : (rademacherSum n b : ℝ) ≤ 0 := by
        exact_mod_cast (show rademacherSum n b ≤ 0 by omega)
      linarith
    have hsq' : (2 * (B : ℝ)) ^ 2 ≤
        (-(rademacherSum n b : ℝ)) ^ 2 := by simpa using hsq
    have hleR : 2 * (B : ℝ) ≤ -(rademacherSum n b : ℝ) :=
      (sq_le_sq₀ (by positivity) hbR).mp hsq'
    simp [rademacherSignEncode, hb]
    exact_mod_cast hleR

/-- Sign symmetry costs at most a factor two when the two-sided large-square
event is sent into a one-sided lower tail. -/
theorem card_largeRademacherSq_le_two_mul_card_tail (B n : ℕ)
    (hscale : 8 * B ^ 2 ≤ n) :
    (largeRademacherSq n).card ≤
      2 * Fintype.card {b : Fin n → Fin 2 //
        (2 * B : ℤ) ≤ rademacherSum n b} := by
  let f : {b : Fin n → Fin 2 // b ∈ largeRademacherSq n} →
      Fin 2 × {b : Fin n → Fin 2 // (2 * B : ℤ) ≤ rademacherSum n b} :=
    fun b ↦ ⟨(rademacherSignEncode n b).1,
      ⟨(rademacherSignEncode n b).2,
        two_mul_le_rademacherSignEncode_of_large B n hscale b b.property⟩⟩
  have hf : Function.Injective f := by
    intro b c h
    apply Subtype.ext
    apply rademacherSignEncode_injective n
    apply Prod.ext
    · exact congrArg (fun x ↦ x.1) h
    · exact congrArg (fun x ↦ x.2.1) h
  calc
    (largeRademacherSq n).card =
        Fintype.card {b : Fin n → Fin 2 // b ∈ largeRademacherSq n} := by
          symm
          apply Fintype.card_of_subtype
          simp
    _ ≤ Fintype.card
        (Fin 2 × {b : Fin n → Fin 2 // (2 * B : ℤ) ≤ rademacherSum n b}) :=
      Fintype.card_le_of_injective f hf
    _ = 2 * Fintype.card {b : Fin n → Fin 2 //
        (2 * B : ℤ) ≤ rademacherSum n b} := by simp

theorem rademacherSum_ge_two_mul_iff (B n : ℕ) (b : Fin n → Fin 2) :
    (2 * B : ℤ) ≤ rademacherSum n b ↔
      2 * ((∑ i, (b i).val) + B) ≤ n := by
  rw [rademacherSum_eq_length_sub_two_mass]
  omega

/-- Uniform one-sided binomial lower tail.  If `n ≥ 8 B²`, at least a
`1/24` fraction of length-`n` bit vectors have mass at most `n/2-B`. -/
theorem uniformBinaryLowerTail_card (B n : ℕ) (hscale : 8 * B ^ 2 ≤ n) :
    2 ^ n ≤ 24 * Fintype.card {b : Fin n → Fin 2 //
      2 * ((∑ i, (b i).val) + B) ≤ n} := by
  let e : {b : Fin n → Fin 2 // (2 * B : ℤ) ≤ rademacherSum n b} ≃
      {b : Fin n → Fin 2 // 2 * ((∑ i, (b i).val) + B) ≤ n} :=
    (Equiv.refl (Fin n → Fin 2)).subtypeEquiv
      (fun b ↦ rademacherSum_ge_two_mul_iff B n b)
  calc
    2 ^ n ≤ 12 * (largeRademacherSq n).card :=
      pow_two_le_twelve_mul_card_largeRademacherSq n
    _ ≤ 12 * (2 * Fintype.card {b : Fin n → Fin 2 //
        (2 * B : ℤ) ≤ rademacherSum n b}) := by
      gcongr
      exact card_largeRademacherSq_le_two_mul_card_tail B n hscale
    _ = 24 * Fintype.card {b : Fin n → Fin 2 //
        2 * ((∑ i, (b i).val) + B) ≤ n} := by
      rw [Fintype.card_congr e]
      ring

/-- Existential interface to the explicit constant-24 lower tail. -/
theorem uniformBinaryLowerTail : UniformBinaryLowerTail :=
  ⟨24, by norm_num, uniformBinaryLowerTail_card⟩

end LeanFormalizations.Gilbreath
