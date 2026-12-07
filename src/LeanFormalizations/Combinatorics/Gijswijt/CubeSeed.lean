/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Rotten
import LeanFormalizations.Combinatorics.Gijswijt.Descent

/-!
# Cubes need seeds

An orbit can pass through an exact cube of its own prefix, `V[:3p] = R³` with `R = V[:p]`, only if
its start already holds a large part of `R³`.  `cubeSeed R` is the least start length whose orbit
regenerates `R³`: every letter of `R³` from that index on is the curling number of the word before
it.

**Data** (`scripts/gijswijt/cube_seed.py`, every root `R ∈ {2,3}^p`, `p ≤ 29`).  The minimum of
`cubeSeed R / p` is between `2.06` and `2.5` for every `p`, except at `p = 4` (`1.5`, root `2223`),
`p = 13` (`1.38`, two roots) and `p = 21` (`0.38`, the period-21 ladder).  So outside three periods
the orbit cannot even generate the whole third copy.  The exceptions are the ladder levels
`4 → 21` (`allStarts_rootDepth_le_three`) and one sporadic pair at `13`.  A general orbit-prefix
search (`scripts/gijswijt/prefix_cube.py`, all starts of length `≤ 22`) agrees: the only orbit-prefix cubes
with a generated end have root period `≤ 21`.

**Why it matters.**  In the reduced configuration of CLSW Conjecture 22
(`no_reduced_configuration`), the word `2 :: V[:M]` at the first `2`-event is an exact cube `R³` with
`|R| = p > 2q`, and its seed is at most `|S| + 1 ≤ 3q < 1.5 p`.  So the cube-seed conjecture,
together with the proved root search over `q ≤ 10` (`reduced_no_later_two_power_le_ten`), proves
Conjecture 22 (`conjecture22_of_cubeSeed`, no `sorry`).
-/

namespace LeanFormalizations.Gijswijt

/-- The cube `R³`. -/
def cube (R : List ℕ) : List ℕ := R ++ R ++ R

/-- Walk down from index `m` while the letter at `m - 1` is the curling number of the word before
it. -/
def cubeSeedGo (W : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if m = 0 then 1 else if curl (W.take m) = W.getD m 0 then cubeSeedGo W m else m + 1

/-- The seed length of `R³`: the least `m ≥ 1` such that every letter of `R³` at index `≥ m` is the
curling number of the word before it. -/
def cubeSeed (R : List ℕ) : ℕ := cubeSeedGo (cube R) (cube R).length

/-- Specification of the walk: from its result up to `m`, every letter is generated. -/
theorem cubeSeedGo_spec (W : List ℕ) :
    ∀ m j, cubeSeedGo W m ≤ j → j < m → curl (W.take j) = W.getD j 0 := by
  intro m
  induction m with
  | zero => intro j _ h; omega
  | succ m ih =>
    intro j h₁ h₂
    simp only [cubeSeedGo] at h₁
    split_ifs at h₁ with h0 hg
    · omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h₂ with h | rfl
      · exact ih j h₁ h
      · exact hg
    · omega

/-- Minimality of the walk: it stops at the first failure going down. -/
theorem cubeSeedGo_le (W : List ℕ) {m₀ : ℕ} (hm : 1 ≤ m₀) :
    ∀ m, (∀ j, m₀ ≤ j → j < m → curl (W.take j) = W.getD j 0) → cubeSeedGo W m ≤ m₀ := by
  intro m
  induction m with
  | zero => intro _; simp [cubeSeedGo]
  | succ m ih =>
    intro h
    simp only [cubeSeedGo]
    split_ifs with h0 hg
    · exact hm
    · exact ih fun j h₁ h₂ => h j h₁ (by omega)
    · by_contra hlt
      exact hg (h m (by omega) (by omega))

theorem length_cube (R : List ℕ) : (cube R).length = 3 * R.length := by
  simp [cube]; omega

/-- Specification (provable): from the seed on, `R³` is self-generated. -/
theorem cubeSeed_spec (R : List ℕ) {j : ℕ} (h₁ : cubeSeed R ≤ j) (h₂ : j < 3 * R.length) :
    curl ((cube R).take j) = (cube R).getD j 0 :=
  cubeSeedGo_spec _ _ j h₁ (by rw [length_cube]; exact h₂)

/-- Minimality (provable): any `m ≥ 1` from which `R³` is self-generated is at least the seed. -/
theorem cubeSeed_le (R : List ℕ) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j, m ≤ j → j < 3 * R.length → curl ((cube R).take j) = (cube R).getD j 0) :
    cubeSeed R ≤ m :=
  cubeSeedGo_le _ hm _ fun j h₁ h₂ => h j h₁ (by rw [length_cube] at h₂; exact h₂)

/-- The ladder root `2223` has seed exactly `1.5` periods, and the period-21 ladder root has seed
`8`. -/
theorem cubeSeed_examples :
    cubeSeed [2,2,2,3] = 6 ∧
      cubeSeed [2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3] = 8 := by
  native_decide

/-- Checked: for every root of length `≤ 12`, the seed is at least `1.5` periods. -/
theorem cubeSeed_small :
    ∀ p ∈ List.range' 1 12, ∀ c < 2 ^ p, 3 * p ≤ 2 * cubeSeed ((bits p c).map (· + 2)) := by
  native_decide

/-- **Cube-seed conjecture — REFUTED** (`not_cubeSeedConjecture`, BoundedCubes.lean: a period-114
necklace has seed 116).  Kept as the premise of the proved bridge `conjecture22_of_cubeSeed`.  An exact cube with a seed of less than `1.5`
periods has period `13` or `21`.  Evidence: exhaustive for `p ≤ 29` (`scripts/gijswijt/cube_seed.py`). -/
def CubeSeedConjecture : Prop :=
  ∀ R : List ℕ, (∀ x ∈ R, x = 2 ∨ x = 3) → 2 * cubeSeed R < 3 * R.length →
    R.length = 13 ∨ R.length = 21

/-- Pairwise form of `aliveDoublyActive_reduced` (provable by the same argument): *any* alive
`3`-event and *any* alive `2`-event are in the reduced configuration. -/
theorem aliveEvents_pair_reduced {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s q c s' p d : ℕ}
    (h₃ : AliveSeamEvent S 3 s) (hw₃ : SeamEventWith S 3 s q c)
    (h₂ : AliveSeamEvent S 2 s') (hw₂ : SeamEventWith S 2 s' p d) :
    s < s' ∧ c = 3 ∧ 2 * q ≤ S.length ∧ d = 3 ∧ 2 * q < p := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · obtain ⟨-, -, hc, hd, hq, hp⟩ :=
      reduced_of_ordered hS (by decide) (Or.inr rfl) (Or.inl rfl) hlt hw₃ hw₂ h₂.2
    exact ⟨hlt, hc, hq, hd, hp⟩
  · subst heq
    exact (not_seamEvent_both_same_step h₂.1 h₃.1).elim
  · obtain ⟨h, -⟩ := reduced_of_ordered hS (by decide) (Or.inl rfl) (Or.inr rfl) hgt hw₂ hw₃ h₃.2
    omega

/-! ### The root search for `q ≤ 10`, proved

An alive `3`-event with exponent `3` pins `ext S s = Y' 3 Y' 3 Y'` with `|Y'| = q - 1`, so the later
orbit is the orbit of that word.  For `q ≤ 10` there are `1023` roots; each orbit with
`curl = 2` at the root dies within `112` steps (`705` such roots), and none passes through an exact
power `2 :: V[:M] = (2 Z')^d`, `d ≥ 2`.  Checked by `native_decide`. -/

/-- All words of length `n` over `{2, 3}`. -/
def words23 : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (words23 n).flatMap fun w => [2 :: w, 3 :: w]

theorem mem_words23 : ∀ Y : List ℕ, (∀ x ∈ Y, x = 2 ∨ x = 3) → Y ∈ words23 Y.length
  | [], _ => by simp [words23]
  | y :: Y, h => by
    simp only [List.length_cons, words23, List.mem_flatMap]
    refine ⟨Y, mem_words23 Y fun x hx => h x (List.mem_cons_of_mem _ hx), ?_⟩
    rcases h y List.mem_cons_self with rfl | rfl <;> simp

/-- Run the orbit until the curling number is `1` (or the fuel runs out). -/
def runDeath : ℕ → List ℕ → List ℕ
  | 0, L => L
  | f + 1, L => if curl L = 1 then L else runDeath f (L ++ [curl L])

private theorem ext_append_curl' (S : List ℕ) (t : ℕ) :
    ext (S ++ [curl S]) t = ext S (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ext, ih]; rfl

theorem runDeath_eq_ext : ∀ (f : ℕ) (W : List ℕ), ∃ T, runDeath f W = ext W T
  | 0, W => ⟨0, rfl⟩
  | f + 1, W => by
    by_cases h : curl W = 1
    · exact ⟨0, by simp [runDeath, h]; rfl⟩
    · obtain ⟨T, hT⟩ := runDeath_eq_ext f (W ++ [curl W])
      exact ⟨T + 1, by simp only [runDeath, h, ↓reduceIte, hT, ext_append_curl']⟩

/-- No prefix `L[:m]`, `n < m ≤ |L|`, makes `2 :: L[:m]` an exact power of exponent `≥ 2`. -/
def noTwoPowerFrom (n : ℕ) (L : List ℕ) : Bool :=
  (List.range' (n + 1) (L.length - n)).all fun m =>
    (List.range (m + 1)).all fun p =>
      !(0 < p && (m + 1) % p == 0 && 2 ≤ (m + 1) / p &&
        (2 :: L.take m == (List.replicate ((m + 1) / p) ((2 :: L.take m).take p)).flatten))

/-- The root `Y'` is fine: either `curl (Y' 3 Y' 3 Y') ≥ 3`, or its orbit dies within `200` steps
with no later exact `2`-power. -/
def reducedRootOK (Y : List ℕ) : Bool :=
  let W := Y ++ 3 :: Y ++ 3 :: Y
  !(curl W < 3) || (curl (runDeath 200 W) == 1 && noTwoPowerFrom W.length (runDeath 200 W))

/-- Checked: every root of length `≤ 9` (so `q ≤ 10`) is fine. -/
theorem reducedRoots_le_ten :
    (List.range 10).all (fun n => (words23 n).all reducedRootOK) = true := by
  native_decide

/-- Unpacking a fine root: the orbit of `W = Y' 3 Y' 3 Y'` dies at some `T`, and no step
`1 ≤ t ≤ T` has `2 :: ext W t` an exact power. -/
theorem reducedRootOK_spec {Y : List ℕ} (hY : reducedRootOK Y = true)
    (hc : curl (Y ++ 3 :: Y ++ 3 :: Y) < 3) :
    ∃ T, curl (ext (Y ++ 3 :: Y ++ 3 :: Y) T) = 1 ∧
      ∀ t, 1 ≤ t → t ≤ T → ∀ p d, 0 < p → 2 ≤ d →
        (ext (Y ++ 3 :: Y ++ 3 :: Y) t).length + 1 = d * p →
        2 :: ext (Y ++ 3 :: Y ++ 3 :: Y) t ≠
          (List.replicate d ((2 :: ext (Y ++ 3 :: Y ++ 3 :: Y) t).take p)).flatten := by
  set W := Y ++ 3 :: Y ++ 3 :: Y with hWdef
  obtain ⟨T, hT⟩ := runDeath_eq_ext 200 W
  simp only [reducedRootOK, ← hWdef, hc, decide_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, hT] at hY
  obtain ⟨hdeath, hno⟩ := hY
  refine ⟨T, hdeath, fun t ht₁ htT p d hp hd hlen => ?_⟩
  have htake : (ext W T).take (W.length + t) = ext W t := by
    have := List.prefix_iff_eq_take.1 (ext_prefix W htT)
    rw [length_ext] at this
    exact this.symm
  rw [length_ext] at hlen
  have hTlen := length_ext W T
  simp only [noTwoPowerFrom, List.all_eq_true, List.mem_range'_1, List.mem_range] at hno
  have hm := hno (W.length + t) ⟨by omega, by omega⟩ p (by nlinarith)
  have hdiv : (W.length + t + 1) / p = d := by
    rw [show W.length + t + 1 = d * p by omega, Nat.mul_div_cancel _ hp]
  rw [htake, hdiv] at hm
  have hmod : (W.length + t + 1) % p = 0 := by
    rw [show W.length + t + 1 = d * p by omega]; simp
  simpa [hp, hd, hmod] using hm

/-- **Root search, `q ≤ 10` (proved).**  `reduced_no_later_two_power` for `q ≤ 10`, without the
`2 q ≤ |S|` hypothesis. -/
theorem reduced_no_later_two_power_le_ten {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s q : ℕ}
    (h₃ : AliveSeamEvent S 3 s) (hw₃ : SeamEventWith S 3 s q 3) (hq' : q ≤ 10)
    {s' p d : ℕ} (hss : s < s') (halive : ∀ u ≤ s', curl (ext S u) ≠ 1) (hp : 0 < p) (hd : 2 ≤ d)
    (hlen : (ext S s').length + 1 = d * p) :
    2 :: ext S s' ≠ (List.replicate d ((2 :: ext S s').take p)).flatten := by
  obtain ⟨hq0, hlenE, hcE, hWE⟩ := hw₃
  set E := ext S s with hEdef
  set Y := E.take (q - 1) with hYdef
  have hEY : E = Y ++ 3 :: Y ++ 3 :: Y := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [List.take_succ_cons] at hWE
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.cons_append, List.cons.injEq, true_and] at hWE
    simpa [hYdef] using hWE
  have hYlet : ∀ x ∈ Y, x = 2 ∨ x = 3 := fun x hx =>
    alive_letters hS h₃.2 x (List.mem_of_mem_take hx)
  have hYlen : Y.length = q - 1 := by
    rw [hYdef, List.length_take]; omega
  have hok : reducedRootOK Y = true := by
    have h := reducedRoots_le_ten
    simp only [List.all_eq_true, List.mem_range] at h
    exact h Y.length (by omega) Y (mem_words23 Y hYlet)
  rw [hEY] at hcE
  obtain ⟨T, hdeath, hno⟩ := reducedRootOK_spec hok hcE
  have hext : ∀ t, ext S (s + t) = ext (Y ++ 3 :: Y ++ 3 :: Y) t := by
    intro t; rw [← ext_ext, ← hEdef, hEY]
  obtain ⟨t, rfl⟩ : ∃ t, s' = s + t := ⟨s' - s, by omega⟩
  have hTt : t < T := by
    by_contra hle
    exact halive (s + T) (by omega) (by rw [hext]; exact hdeath)
  rw [hext] at hlen ⊢
  exact hno t (by omega) hTt.le p d hp hd hlen

/-- **Bridge** (provable).  Take the *first* alive `2`-event.  Before it, prefixing `2` changes no
curling number, so every letter of `2 :: V[:M] = R³` past index `|S|` is a curling number:
`cubeSeed R ≤ |S| + 1 ≤ 3q < 1.5 p`.  The conjecture forces `p ∈ {13, 21}`, so `q ≤ 10`, which
`reduced_no_later_two_power_le_ten` rules out. -/
theorem conjecture22_of_cubeSeed (h : CubeSeedConjecture) : CLSWConjecture22 := by
  apply conjecture22_of_not_aliveDoublyActive
  intro S hS ⟨h₂ex, ⟨s, h₃⟩⟩
  classical
  obtain ⟨s', h₂, hmin⟩ : ∃ s', AliveSeamEvent S 2 s' ∧ ∀ u < s', ¬ AliveSeamEvent S 2 u :=
    ⟨Nat.find h₂ex, Nat.find_spec h₂ex, fun u hu => Nat.find_min h₂ex hu⟩
  obtain ⟨q, c, hw₃⟩ := h₃.1
  obtain ⟨p, d, hw₂⟩ := h₂.1
  obtain ⟨hss, rfl, -, rfl, hqp⟩ := aliveEvents_pair_reduced hS h₃ hw₃ h₂ hw₂
  -- no `2`-event before `s'`, so prefixing `2` keeps every earlier curling number
  have hno : ∀ u < s', curl (2 :: ext S u) = curl (ext S u) := by
    intro u hu
    rcases curl_cons_eq_or_power 2 (ext S u) with h' | h'
    · exact h'
    · exact absurd ⟨h', fun v hv => h₂.2 v (by omega)⟩ (hmin u hu)
  have htake : ∀ u ≤ s', (ext S s').take (S.length + u) = ext S u := by
    intro u hu
    have := List.prefix_iff_eq_take.1 (ext_prefix S hu)
    rw [length_ext] at this
    exact this.symm
  have hE := hw₃.2.1
  rw [length_ext] at hE
  obtain ⟨hp, hM, -, hW⟩ := hw₂
  have hFlen : (ext S s').length = S.length + s' := length_ext S s'
  have hRlen : ((2 :: ext S s').take p).length = p := by
    rw [List.length_take, List.length_cons]; omega
  have hcube : cube ((2 :: ext S s').take p) = 2 :: ext S s' := by
    conv_rhs => rw [hW]
    simp [cube, List.replicate_succ, List.append_assoc]
  have hgen : ∀ j, S.length + 1 ≤ j → j < 3 * ((2 :: ext S s').take p).length →
      curl ((cube ((2 :: ext S s').take p)).take j) = (cube ((2 :: ext S s').take p)).getD j 0 := by
    intro j hj₁ hj₂
    rw [hcube]
    rw [hRlen] at hj₂
    obtain ⟨u, rfl⟩ : ∃ u, j = S.length + u + 1 := ⟨j - S.length - 1, by omega⟩
    have hu : u < s' := by omega
    rw [List.take_succ_cons, List.getD_cons_succ,
      ext_getD_generated S (by omega) (by omega), htake u hu.le, hno u hu]
  have hseed : cubeSeed ((2 :: ext S s').take p) ≤ S.length + 1 :=
    cubeSeed_le _ (by omega) hgen
  have hRlet : ∀ x ∈ (2 :: ext S s').take p, x = 2 ∨ x = 3 := by
    intro x hx
    rcases List.mem_cons.1 (List.mem_of_mem_take hx) with rfl | hx'
    · exact Or.inl rfl
    · exact alive_letters hS h₂.2 x hx'
  have h1321 := h _ hRlet (by rw [hRlen]; omega)
  rw [hRlen] at h1321
  exact reduced_no_later_two_power_le_ten hS h₃ hw₃ (by omega) hss h₂.2 hp (by norm_num) hM hW

/-! ## Self-generated third copies: four necklaces

`cubeSeed R ≤ 2|R|` says the whole third copy of `R³` is self-generated: for every `i`, the
curling number of `R R R[:i]` is `R[i]`.  This is a property of the cyclic word `R` alone.
Over every root with `|R| ≤ 29` (`scripts/gijswijt/cube_seed.py`), exactly four necklaces have it, each
with all of its rotations: `2`, `2223`, `2223222322233` and `222322232232223222323`.  These are
the period-4 ladder family (`4 → 13`, `4 → 21`).  The necklace conjecture implies the cube-seed
conjecture, hence CLSW Conjecture 22. -/

/-- The four known necklaces whose cube has a self-generated third copy. -/
def necklaces : List (List ℕ) :=
  [[2], [2,2,2,3], [2,2,2,3,2,2,2,3,2,2,2,3,3],
    [2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3]]

/-- Checked: for every root of length `≤ 13`, the third copy of `R³` is self-generated exactly
when `R` is a rotation of one of the known necklaces. -/
theorem thirdCopy_small :
    ∀ p ∈ List.range' 1 13, ∀ c < 2 ^ p,
      let R := (bits p c).map (· + 2)
      (decide (cubeSeed R ≤ 2 * p)) =
        necklaces.any fun N => N.length == p && (List.range p).any fun k => N.rotate k == R := by
  native_decide

/-- **Necklace conjecture — REFUTED** (`not_necklaceConjecture`, BoundedCubes.lean: SAT finds
necklaces at periods 90 and 114).  Original statement:  A cube whose third copy is self-generated has a
rotation of one of the four known necklaces as its root.  Evidence: exhaustive for `|R| ≤ 29`; SAT (`scripts/gijswijt/necklace_sat.py`, CaDiCaL, matching brute
force for `p ≤ 24`) finds no others for `p ≤ 84`. -/
def NecklaceConjecture : Prop :=
  ∀ R : List ℕ, (∀ x ∈ R, x = 2 ∨ x = 3) → R ≠ [] → cubeSeed R ≤ 2 * R.length →
    ∃ N ∈ necklaces, ∃ k, R = N.rotate k

/-- Checked: every rotation of the necklaces `2` and `2223` has a seed of at least `1.5` periods. -/
theorem cubeSeed_rotate_small :
    (∀ k < 1, 3 * 1 ≤ 2 * cubeSeed ([2].rotate k)) ∧
      ∀ k < 4, 3 * 4 ≤ 2 * cubeSeed ([2,2,2,3].rotate k) := by
  native_decide

/-- The necklace conjecture implies the cube-seed conjecture (provable: a seed below `1.5`
periods is below `2`; periods `1` and `4` are excluded by `cubeSeed_rotate_small`). -/
theorem cubeSeedConjecture_of_necklace (h : NecklaceConjecture) : CubeSeedConjecture := by
  intro R hR hlt
  have hne : R ≠ [] := by
    rintro rfl
    simp [cubeSeed, cube, cubeSeedGo] at hlt
  obtain ⟨N, hN, k, rfl⟩ := h R hR hne (by omega)
  have hNne : N ≠ [] := by rintro rfl; exact hne rfl
  have hk : k % N.length < N.length := Nat.mod_lt _ (List.length_pos_iff.2 hNne)
  rw [List.length_rotate] at hlt ⊢
  rw [← List.rotate_mod] at hlt
  generalize k % N.length = j at hk hlt
  simp only [necklaces, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · exact absurd hlt (not_lt.2 (cubeSeed_rotate_small.1 j hk))
  · exact absurd hlt (not_lt.2 (cubeSeed_rotate_small.2 j hk))
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **CLSW Conjecture 22 follows from the necklace conjecture.** -/
theorem conjecture22_of_necklace (h : NecklaceConjecture) : CLSWConjecture22 :=
  conjecture22_of_cubeSeed (cubeSeedConjecture_of_necklace h)

/-- A near-necklace of period 40 (`scripts/gijswijt/necklace_core.py near 40 17`). -/
def nearNecklace40 : List ℕ := [2,3,3,2,2,2,3,2,2,2,3,2,2,2,3,3,3,2,2,2,3,2,2,2,3,2,2,2,3,3,2,2,2,3,2,2,2,3,2,2]

/-- **No local proof.**  `nearNecklace40` satisfies the self-generation condition at every position
except `17`.  For `p = 40` and `p = 50` the minimised UNSAT core of `scripts/gijswijt/necklace_core.py` is
*every* position, so dropping any single constraint admits a solution: a proof of the necklace
conjecture must use all `p` positions at once. -/
theorem nearNecklace40_one_defect :
    ∀ i < 40, (curl (nearNecklace40 ++ nearNecklace40 ++ nearNecklace40.take i) =
      nearNecklace40.getD i 0 ↔ i ≠ 17) := by
  native_decide

/-! ### The sibling's necklaces track its ladder

For the lossy-001 sibling (`lossyList`: curls 2, 3 write `0`, curl 4 writes `1`), the same
condition reads: a `1` exactly where a fourth power ends, and no fifth power.  Its self-generating
necklaces up to period 60 sit at periods 1, 5, 18, 21 and 36 (`scripts/gijswijt/necklace_sat.py … sibling`,
checked against brute force for `p ≤ 24`).  Its ladder is `1 → 5 → 36 → 268`.  CNC's necklaces up to
period 84 sit at 1, 4, 13 and 21 (later SAT runs add 90 and 114).
The necklace conjecture said CNC parts from its sibling here, with no ladder level past 21.  It is
false: CNC's ladder continues 114, 621, 3384, … by a two-cube recursion (`ladderWord`,
BoundedCubes.lean). -/

/-- The sibling's self-generation condition. -/
def siblingSelfGen (R : List ℕ) : Bool :=
  (List.range R.length).all fun i =>
    let c := curl (R ++ R ++ R.take i)
    2 ≤ c && c ≤ 4 && (if c = 4 then 1 else 0) == R.getD i 0

/-- The sibling's period-36 necklace, at its ladder level 36. -/
def siblingNecklace36 : List ℕ := [0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]

theorem siblingNecklace36_selfGen : siblingSelfGen siblingNecklace36 = true := by
  native_decide

/-- **Headroom adds a level.**  Allow the letter `4` (death only at a fifth power): this period-42
word self-generates, with its `4` written after the run `3333` (`scripts/gijswijt/necklace_sat.py 15 60 cap5`
finds necklaces at periods 1, 4, 13, 21 and 42 only, for `p ≤ 60`).  The guess drawn from this, that CNC's
ladder stops at 21 for want of a fourth power, is false (`ladderWord`, BoundedCubes.lean). -/
def headroomNecklace42 : List ℕ := [2,2,2,3,2,2,2,3,2,2,2,3,3,2,2,2,3,2,2,2,3,2,2,2,3,3,2,2,2,3,2,2,2,3,2,2,2,3,3,3,3,4]

theorem headroomNecklace42_selfGen :
    ∀ i < 42, curl (headroomNecklace42 ++ headroomNecklace42 ++ headroomNecklace42.take i) =
      headroomNecklace42.getD i 0 := by
  native_decide

end LeanFormalizations.Gijswijt
