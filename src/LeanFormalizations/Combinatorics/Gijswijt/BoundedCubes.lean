/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CubeSeed
import LeanFormalizations.Combinatorics.Gijswijt.Chains

/-!
# Bounded cubes: a deterministic route to CNC for `{2,3}` starts

An immortal orbit of a `{2,3}` start writes only `2`s and `3`s (`immortal_mem_start`), so each
letter is `3` exactly when the word before it ends in a cube.  If from some point on every cube had
period `≤ P`, the next letter would be a function of the last `3P` letters.  That is a finite-state
rule, so the orbit would be eventually periodic, which `immortal_not_eventuallyPeriodic` forbids.
So **an immortal `{2,3}` orbit ends in cubes of unbounded period** (`immortal_long_cubes`).  This
sharpens Lemma A (`immortal_long_witnesses`), whose long witnesses could be squares.

Hence any uniform bound on far-out cube periods proves CNC for `{2,3}` starts
(`cnc23_of_boundedCubes`).

**Data, and its refutation** (see the last section: `BoundedCubes 21` is false).  Random data (`scripts/gijswijt/cube_periods_far.py`, `scripts/gijswijt/cube_periods_random.py`):  Over every `{2,3}`
start of length `n ≤ 22`, every cube suffix of `V[:L]` with `L ≥ 2n` has period `≤ 21`, and `21`
occurs from `n = 8` on.  The same holds for 200,000 seeded random starts at `n = 30, 40, 60, 100`.
The bound is the same `21` as the top ladder level and the largest self-generating necklace
(`NecklaceConjecture`): far from its start, an orbit seems unable to build a cube beyond the ladder.
-/

namespace LeanFormalizations.Gijswijt

/-- `l` ends in a cube of period exactly `y`. -/
def EndsInCube (l : List ℕ) (y : ℕ) : Prop :=
  0 < y ∧ 3 * y ≤ l.length ∧ ∀ t, l.length - 2 * y ≤ t → t < l.length → l.getD t 0 = l.getD (t - y) 0

/-- Reversed-window form of a cube: `r` begins with a cube of period `y`. -/
def CubeR (r : List ℕ) (y : ℕ) : Prop :=
  0 < y ∧ 3 * y ≤ r.length ∧ ∀ s, s < 2 * y → r.getD s 0 = r.getD (s + y) 0

theorem getD_reverse' {l : List ℕ} {s : ℕ} (hs : s < l.length) :
    l.reverse.getD s 0 = l.getD (l.length - 1 - s) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getD_eq_getElem _ _ (by omega),
    List.getElem_reverse]

theorem endsInCube_iff_cubeR {l : List ℕ} {y : ℕ} : EndsInCube l y ↔ CubeR l.reverse y := by
  unfold EndsInCube CubeR
  rw [List.length_reverse]
  refine and_congr_right fun hy => and_congr_right fun h3 => ?_
  constructor
  · intro h s hs
    rw [getD_reverse' (by omega), getD_reverse' (by omega)]
    have := h (l.length - 1 - s) (by omega) (by omega)
    rw [this, show l.length - 1 - s - y = l.length - 1 - (s + y) by omega]
  · intro h t ht1 ht2
    have := h (l.length - 1 - t) (by omega)
    rw [getD_reverse' (by omega), getD_reverse' (by omega)] at this
    rw [show l.length - 1 - (l.length - 1 - t) = t by omega,
      show l.length - 1 - (l.length - 1 - t + y) = t - y by omega] at this
    exact this

theorem getD_take' {r : List ℕ} {K s : ℕ} (hs : s < K) : (r.take K).getD s 0 = r.getD s 0 := by
  simp [List.getD_eq_getElem?_getD, hs]

theorem cubeR_take_iff {r : List ℕ} {y K : ℕ} (hK : 3 * y ≤ K) :
    CubeR (r.take K) y ↔ CubeR r y := by
  unfold CubeR
  rw [List.length_take]
  refine and_congr_right fun hy => ?_
  constructor
  · rintro ⟨h3, h⟩
    refine ⟨by omega, fun s hs => ?_⟩
    have := h s hs
    rwa [getD_take' (by omega), getD_take' (by omega)] at this
  · rintro ⟨h3, h⟩
    refine ⟨by omega, fun s hs => ?_⟩
    rw [getD_take' (by omega), getD_take' (by omega)]
    exact h s hs

theorem cubeR_of_prefix {Y r : List ℕ} (hY : Y ≠ []) (h : (List.replicate 3 Y).flatten <+: r) :
    CubeR r Y.length := by
  obtain ⟨t, rfl⟩ := h
  have hy := List.length_pos_of_ne_nil hY
  refine ⟨hy, by simp; omega, fun s hs => ?_⟩
  have e1 : (List.replicate 3 Y).flatten ++ t = (Y ++ Y) ++ (Y ++ t) := by
    simp [List.replicate_succ]
  have e2 : (List.replicate 3 Y).flatten ++ t = Y ++ ((Y ++ Y) ++ t) := by
    simp [List.replicate_succ]
  rw [e1, List.getD_append (Y ++ Y) (Y ++ t) _ _ (by simp; omega), ← e1, e2,
    List.getD_append_right Y ((Y ++ Y) ++ t) 0 (s + Y.length) (by omega), Nat.add_sub_cancel,
    List.getD_append (Y ++ Y) t _ _ (by simp; omega)]

theorem getD_flatten_replicate (Y : List ℕ) (k s : ℕ) (hs : s < k * Y.length) :
    (List.replicate k Y).flatten.getD s 0 = Y.getD (s % Y.length) 0 := by
  induction k generalizing s with
  | zero => simp at hs
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases Nat.lt_or_ge s Y.length with h | h
    · rw [List.getD_append _ _ _ _ h, Nat.mod_eq_of_lt h]
    · rw [List.getD_append_right _ _ _ _ h, ih _ (by rw [Nat.succ_mul] at hs; omega),
        ← Nat.mod_eq_sub_mod h]

theorem eq_of_getD {a b : List ℕ} (hl : a.length = b.length)
    (h : ∀ s < a.length, a.getD s 0 = b.getD s 0) : a = b :=
  List.ext_getElem hl fun s h1 h2 => by
    have := h s h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem prefix_of_cubeR {r : List ℕ} {y : ℕ} (h : CubeR r y) :
    (List.replicate 3 (r.take y)).flatten <+: r := by
  obtain ⟨hy, h3, h⟩ := h
  have hmod : ∀ s, s < 3 * y → r.getD s 0 = r.getD (s % y) 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      rcases Nat.lt_or_ge s y with hsy | hsy
      · rw [Nat.mod_eq_of_lt hsy]
      · have := h (s - y) (by omega)
        rw [Nat.sub_add_cancel hsy] at this
        rw [← this, ih (s - y) (by omega) (by omega), ← Nat.mod_eq_sub_mod hsy]
  have hTy : (r.take y).length = y := by simp; omega
  have e : (List.replicate 3 (r.take y)).flatten = r.take (3 * y) := by
    apply eq_of_getD
    · simp; omega
    · intro s hs
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, hTy,
        smul_eq_mul] at hs
      rw [getD_flatten_replicate _ _ _ (by rw [hTy]; omega), hTy, getD_take' (Nat.mod_lt _ hy),
        getD_take' hs, hmod s hs]
  rw [e]
  exact List.take_prefix _ _

/-- A cube ending `l` forces curling number at least `3`. -/
theorem three_le_curl_of_endsInCube {l : List ℕ} {y : ℕ} (h : EndsInCube l y) : 3 ≤ curl l := by
  have hc := endsInCube_iff_cubeR.1 h
  have hy : l.reverse.take y ≠ [] := by
    obtain ⟨hy, h3, -⟩ := hc
    simp [List.take_eq_nil_iff]; constructor <;> [omega; (intro he; simp [he] at h3; omega)]
  exact curl_ge (endsInPower_iff.2 ⟨_, hy, prefix_of_cubeR hc⟩)

/-- A curling number at least `3` comes from some cube suffix. -/
theorem exists_endsInCube {l : List ℕ} (hl : l ≠ []) (h3 : 3 ≤ curl l) : ∃ y, EndsInCube l y := by
  obtain ⟨Y, hY, hp⟩ := endsInPower_iff.1 (endsInPower_mono (curl_isGreatest hl).1 h3)
  exact ⟨Y.length, endsInCube_iff_cubeR.2 (cubeR_of_prefix hY hp)⟩

/-- **Lemma A for cubes** (proved like `immortal_long_witnesses`).  An immortal
`{2,3}` orbit ends, infinitely often, in a cube whose every period exceeds `P`: its letter there is
`3` although no cube of period `≤ P` ends there. -/
theorem immortal_long_cubes {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) (h : Immortal S)
    (P N : ℕ) : ∃ n ≥ N, curl (ext S n) = 3 ∧ ∀ y ≤ P, ¬ EndsInCube (ext S n) y := by
  classical
  by_contra hcon
  push Not at hcon
  let K := 3 * P
  let G : List ℕ → ℕ := fun u => if ∃ y ≤ P, CubeR u y then 3 else 2
  let st : ℕ → List ℕ := fun n => (ext S n).reverse.take K
  have hcube : ∀ n y, y ≤ P → (EndsInCube (ext S n) y ↔ CubeR (st n) y) := by
    intro n y hy
    rw [endsInCube_iff_cubeR, cubeR_take_iff (by omega)]
  have hG : ∀ n ≥ N, curl (ext S n) = G (st n) := by
    intro n hn
    rcases hS _ (immortal_mem_start h n) with h2 | h3
    · have : ¬ ∃ y ≤ P, CubeR (st n) y := by
        rintro ⟨y, hy, hc⟩
        have := three_le_curl_of_endsInCube ((hcube n y hy).2 hc)
        omega
      simp only [G, this, ite_false, h2]
    · obtain ⟨y, hy, hc⟩ := hcon n hn h3
      have : ∃ y ≤ P, CubeR (st n) y := ⟨y, hy, (hcube n y hy).1 hc⟩
      simp only [G, this, ite_true, h3]
  have hst : ∀ n ≥ N, st (n + 1) = (G (st n) :: st n).take K := by
    intro n hn
    rw [← hG n hn]
    simp only [st, ext, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact take_cons_take _ _ _
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun m => st (N + m)) (t := {u | u.length ≤ K ∧ ∀ x ∈ u, x ≤ S.sum})
    (fun m => ⟨by simp [st], fun x hx => List.le_sum_of_mem ((ext_mem_start h _).2 x
      (List.mem_reverse.1 (List.mem_of_mem_take hx)))⟩) (finite_bounded_lists _ _)
  have hall : ∀ t, st (N + a + t) = st (N + b + t) := by
    intro t
    induction t with
    | zero => simpa using heq
    | succ t ih =>
      rw [← add_assoc, hst _ (by omega), ih, ← hst _ (by omega), add_assoc]
  apply immortal_not_eventuallyPeriodic h
  refine ⟨b - a, S.length + N + a, by omega, fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, i = S.length + (N + a + t) := ⟨i - S.length - N - a, by omega⟩
  rw [show S.length + (N + a + t) + (b - a) = S.length + (N + b + t) by omega, orbit_length_add,
    orbit_length_add, hG _ (by omega), hG _ (by omega), hall]

/-- Far-out cubes have period at most `P`: past twice the start length, every cube ending an
alive orbit word has period `≤ P`. -/
def BoundedCubes (P : ℕ) : Prop :=
  ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ∀ n, 2 * S.length ≤ (ext S n).length →
    (∀ u ≤ n, curl (ext S u) ≠ 1) → ∀ y, EndsInCube (ext S n) y → y ≤ P

/-- **Any uniform cube bound proves CNC for `{2,3}` starts** (from `immortal_long_cubes`). -/
theorem cnc23_of_boundedCubes {P : ℕ} (h : BoundedCubes P) :
    ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ Immortal S := by
  intro S hS hI
  obtain ⟨n, hn, h3, hno⟩ := immortal_long_cubes hS hI P S.length
  have hne : ext S n ≠ [] := by
    intro he; apply hI n; rw [he]; rfl
  obtain ⟨y, hy⟩ := exists_endsInCube hne (by omega)
  have := h S hS n (by rw [length_ext]; omega) (fun u _ => hI u) y hy
  exact hno y this hy

/-! ### Refuted: far-out cubes are not bounded by 21 (2026-10-09, night)

The SAT necklace search (`scripts/gijswijt/necklace_sat.py`, p ≤ 120) found self-generating necklaces at
periods 90 (six) and 114 (two), past the range of every earlier search.  One rotation of a
period-114 necklace, `counter114`, builds its cube from a seed of only 116 letters
(`cubeSeed_counter114`).  The orbit of the start `(cube counter114).take 116` therefore ends, at
length 342 ≥ 2 · 116, in a cube of period 114.  So `BoundedCubes 21` is false
(`not_boundedCubes_21`), as are `CubeSeedConjecture` and `NecklaceConjecture`.  The bridges
`cnc23_of_boundedCubes` and `conjecture22_of_cubeSeed` stay proved, but their premises are now
open only for larger bounds or refined exception sets.  The random-start evidence for the bound 21
(all starts ≤ 22, 200,000 random starts) had no power against starts shaped like a cube. -/

/-- A period-114 self-generating necklace, rotated to its least seed. -/
def counter114 : List ℕ := [2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3]

theorem cubeSeed_counter114 : cubeSeed counter114 = 116 := by
  native_decide

/-- The orbit of the 116-letter seed regenerates the whole cube. -/
theorem ext_counter114 : ext ((cube counter114).take 116) 226 = cube counter114 := by
  native_decide

theorem counter114_length : counter114.length = 114 := rfl

theorem counter114_letters : ∀ x ∈ counter114, x = 2 ∨ x = 3 := by decide

theorem cube_counter114_letters : ∀ x ∈ cube counter114, x = 2 ∨ x = 3 := by
  intro x hx
  simp only [cube, List.mem_append, or_assoc] at hx
  rcases hx with h | h | h <;> exact counter114_letters x h

theorem endsInCube_cube_counter114 : EndsInCube (cube counter114) 114 := by
  rw [endsInCube_iff_cubeR]
  have e : (cube counter114).reverse = (List.replicate 3 counter114.reverse).flatten := by
    simp [cube, List.replicate_succ]
  have := cubeR_of_prefix (r := (cube counter114).reverse) (Y := counter114.reverse)
    (by simp [← List.length_pos_iff, counter114_length]) (by rw [e])
  rwa [List.length_reverse, counter114_length] at this

theorem not_boundedCubes_21 : ¬ BoundedCubes 21 := by
  intro h
  set S := (cube counter114).take 116 with hSdef
  have hS : ∀ x ∈ S, x = 2 ∨ x = 3 := fun x hx =>
    cube_counter114_letters x (List.mem_of_mem_take hx)
  have hSlen : S.length = 116 := by simp [hSdef, cube, counter114_length]
  have hext := ext_counter114
  rw [← hSdef] at hext
  have hlen : (ext S 226).length = 342 := by rw [hext]; simp [cube, counter114_length]
  have halive : ∀ u ≤ 226, curl (ext S u) ≠ 1 := by
    intro u hu
    rcases Nat.lt_or_ge u 226 with hlt | hge
    · obtain ⟨t, ht⟩ := ext_prefix S (show u + 1 ≤ 226 by omega)
      have hl : (ext S u).length = S.length + u := length_ext S u
      have hmem : curl (ext S u) ∈ cube counter114 := by
        rw [← hext, ← ht]
        simp [ext]
      rcases cube_counter114_letters _ hmem with h2 | h3 <;> omega
    · obtain rfl : u = 226 := by omega
      rw [hext]
      have := three_le_curl_of_endsInCube endsInCube_cube_counter114
      omega
  have := h S hS 226 (by rw [hlen, hSlen]; norm_num) halive 114 (by rw [hext]; exact endsInCube_cube_counter114)
  omega

theorem not_cubeSeedConjecture : ¬ CubeSeedConjecture := by
  intro h
  have := h counter114 counter114_letters (by rw [cubeSeed_counter114, counter114_length]; norm_num)
  rw [counter114_length] at this
  omega

theorem not_necklaceConjecture : ¬ NecklaceConjecture := by
  intro h
  obtain ⟨N, hN, k, hk⟩ := h counter114 counter114_letters (by decide)
    (by rw [cubeSeed_counter114, counter114_length]; norm_num)
  have hl := congrArg List.length hk
  rw [List.length_rotate, counter114_length] at hl
  simp only [necklaces, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl <;> simp at hl

/-- **The ladder does not stop at 21.**  At anchor 111 of the 116-letter seed's orbit, witnesses
of periods 4, 7, 21 and 114 stack up: root depth 4 (`scripts/gijswijt/chaindepth.py` logic).  The beliefs
`powerStart_rootDepth_le_three` and `allStarts_rootDepth_le_three` are stated for starts of length
`≤ 22` and `≤ 28`, so they survive, but they are small-start facts, not a cap.  The orbit dies two
steps after completing its period-114 cube, at length 344, like the sibling's ladder. -/
theorem rootDepth_counter114 :
    let l := lifeList 400 ((cube counter114).take 116)
    l.length = 344 ∧ rootDepth l 116 111 = 4 := by
  native_decide

/-! ### The ladder climbs: 1 → 4 → 21 → 114 → 621

The 197-letter start `ladderStart197` (a prefix of the cube of a rotated period-114 necklace) has
an orbit of length 1865 whose word `V[:1863]` is an exact cube of period 621: the next ladder
level, seeded by 0.32 periods.  The periods so far fit `p_(k+1) = 6 p_k − 3 p_(k−1)` (growth
`3 + √6 ≈ 5.45`).  The recursion is real (next section: two cubes glued with overlaps `q`, `2q`),
and level 3384 exists, though no prefix of any rotation of the 621-word, with seed length in
0.3p–2.4p, climbs to it (`scripts/gijswijt/ladder_next.py`).  Long tails follow: tail 1668 from 197 letters, and tail 3378 from the
294-letter start `ladderStart294` (ratio 11.5; CLSW's records up to `n = 77` have ratio ≤ 2.25).
Checked by two independent implementations (numba, pure Python); too long for `native_decide`. -/

def ladderStart197 : List ℕ := [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2]

def ladderStart294 : List ℕ := [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2]

/-- The period-621 ladder word (the first 621 letters of the orbit of `ladderStart197`). -/
def ladder621 : List ℕ := [2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3,2,2,2,3,2,2,2,3]

/-- Checked numerically: the 621-word is a self-generating necklace. -/
theorem ladder621_selfGen :
    ∀ i < 621, curl (ladder621 ++ ladder621 ++ ladder621.take i) = ladder621.getD i 0 := by
  sorry

/-- Checked numerically: tail 1668 from 197 letters, ending in the cube of `ladder621`. -/
theorem ladderStart197_orbit :
    (lifeList 3000 ladderStart197).length = 1865 ∧
      (lifeList 3000 ladderStart197).take 1863 = cube ladder621 := by
  sorry

/-- Checked numerically: tail 3378 from 294 letters. -/
theorem ladderStart294_orbit : (lifeList 4000 ladderStart294).length = 3672 := by
  sorry

/-! ### The ladder is a recursion: two cubes, overlaps `q` and `2q`

Every ladder level is two cubes of the level below, glued around a circle.  Let `L` be the level-`k`
word (period `p`) and `q` the period one level further down.  Put `U = L.rotate q` and
`V = U.rotate q`.  The level-`(k+1)` word is `U³` followed by `V³`, where `V³` overlaps the end of
`U³` by `q` letters and wraps onto the start of `U³` by `2q` (`glue_twoCubes`).  Its period is
`6p − 3q`, which is the fitted recurrence.  The same parameters work at every level:
`4 → 21 → 114 → 621 → 3384 → 18441`, and every word so built is a self-generating necklace
(`scripts/gijswijt/ladder_glue.py`).  Whether every level self-generates is `LadderConjecture`; finitely
many verified levels do not prove it.

The construction accounts for both period-114 SAT necklaces (`ladderWord_two`) and both period-621
necklaces.  The six period-90 necklaces are mixed: a 21-cube glued to a 13-cube, overlap 12.  Both
children of a 90-necklace (periods 477 and 501) self-generate too, so the necklaces form a tree.
-/

/-- Two-cube gluing: the cube of `U = L.rotate q`, then the cube of `U.rotate q` from its `q`-th
letter on, cut to period `6|L| − 3q`. -/
def glue (L : List ℕ) (q : ℕ) : List ℕ :=
  (cube (L.rotate q) ++ (cube ((L.rotate q).rotate q)).drop q).take (6 * L.length - 3 * q)

/-- The ladder: level `k` paired with level `k - 1`, from `(2223, 2)`. -/
def ladderPair : ℕ → List ℕ × List ℕ
  | 0 => ([2,2,2,3], [2])
  | k + 1 => (glue (ladderPair k).1 (ladderPair k).2.length, (ladderPair k).1)

/-- The level-`k` ladder word: periods 4, 21, 114, 621, 3384, 18441, … -/
def ladderWord (k : ℕ) : List ℕ := (ladderPair k).1

/-- `R` is a self-generating necklace: the orbit of `R²` writes `R` again. -/
def SelfGen (R : List ℕ) : Prop :=
  ∀ i < R.length, curl (R ++ R ++ R.take i) = R.getD i 0

instance (R : List ℕ) : Decidable (SelfGen R) := by unfold SelfGen; infer_instance

/-- `glue L q` really is two cubes: the second agrees with the first on the `q`-letter overlap,
and its last `2q` letters are the first `2q` letters of the word. -/
def twoCubes (L : List ℕ) (q : ℕ) : Bool :=
  let p := L.length
  let U := L.rotate q
  let V3 := cube (U.rotate q)
  V3.take q == (cube U).drop (3 * p - q) && V3.drop (3 * p - 2 * q) == (cube U).take (2 * q)

theorem ladderWord_lengths :
    (List.range 6).map (fun k => (ladderWord k).length) = [4, 21, 114, 621, 3384, 18441] := by
  native_decide

theorem glue_twoCubes : ∀ k < 5, twoCubes (ladderWord k) (ladderPair k).2.length = true := by
  native_decide

/-- Level 2 is the period-114 counterexample necklace, rotated. -/
theorem ladderWord_two : ladderWord 2 = counter114.rotate 46 := by
  native_decide

theorem ladderWord_selfGen_le_two : ∀ k < 3, SelfGen (ladderWord k) := by
  native_decide

/-- Checked numerically (`scripts/gijswijt/ladder_glue.py`, numba): levels 3, 4 and 5 (periods 621, 3384,
18441) self-generate.  Too long for `native_decide`. -/
theorem ladderWord_selfGen_three_to_five :
    SelfGen (ladderWord 3) ∧ SelfGen (ladderWord 4) ∧ SelfGen (ladderWord 5) := by
  sorry

/-- **Ladder conjecture**: every level of the glue recursion self-generates.  Evidence: levels
0–5 (`ladderWord_selfGen_le_two`, `ladderWord_selfGen_three_to_five`).  It says nothing about
CNC directly: the orbit of `R²` dies two letters after replaying `R`, so the ladder bounds no
tail.  What it rules out is any proof of CNC that caps the necklaces. -/
def LadderConjecture : Prop := ∀ k, SelfGen (ladderWord k)

/-! ### Small seeds recur: no uniform cube bound

Seeds split sharply between sibling necklaces in the glue tree.  Along one lineage they alternate
(least seed over all rotations, `scripts/gijswijt/ladder_glue.py`, `scripts/gijswijt/cube_seed.py`-style scans):
21 → 8 letters (0.38 p), `counter114` → 116 (1.02 p), `ladder621` → 197 (0.32 p),
`ladder3384` → 3386 (1.00 p), `ladder18441` → 5816 (0.315 p).  The other branches need about
1.5–1.75 periods.  At the odd levels the least seed starts at the second parent cube.  Every seed
here is below 1.5 periods, so each puts a cube of the level's period past twice the start's
length (`not_boundedCubes_of_seed`).  So, numerically, `BoundedCubes P` fails for every `P` up to
18440 (`not_boundedCubes_18440`).  Refuting every bound needs small seeds at every level, which
is conjectural even granting `LadderConjecture`; the believed statement is
`NoUniformCubeBound`.  Tails along this lineage stay linear: about `8.5 n` at the odd levels. -/

/-- The small-seed period-3384 necklace: a child of `ladder621` in the glue tree. -/
def ladder3384 : List ℕ := glue (ladder621.rotate 300) 114

/-- The small-seed period-18441 necklace: a child of `ladder3384`. -/
def ladder18441 : List ℕ := glue (ladder3384.rotate 1749) 621

theorem ladder3384_length : ladder3384.length = 3384 := by native_decide

theorem ladder18441_length : ladder18441.length = 18441 := by native_decide

theorem endsInCube_cube {R : List ℕ} (hne : R ≠ []) : EndsInCube (cube R) R.length := by
  rw [endsInCube_iff_cubeR]
  have e : (cube R).reverse = (List.replicate 3 R.reverse).flatten := by
    simp [cube, List.replicate_succ]
  have := cubeR_of_prefix (r := (cube R).reverse) (Y := R.reverse)
    (by simpa using hne) (by rw [e])
  rwa [List.length_reverse] at this

/-- **A seed under 1.5 periods refutes the cube bound below the period.**  If the orbit of the
first `m` letters of `R³` regenerates all of `R³`, and `2m ≤ 3|R|`, then `BoundedCubes (|R| − 1)`
fails. -/
theorem not_boundedCubes_of_seed {R : List ℕ} {m : ℕ} (hR : ∀ x ∈ R, x = 2 ∨ x = 3)
    (hne : R ≠ []) (hm : 2 * m ≤ 3 * R.length)
    (hext : ext ((cube R).take m) (3 * R.length - m) = cube R) :
    ¬ BoundedCubes (R.length - 1) := by
  intro h
  have hRpos := List.length_pos_of_ne_nil hne
  have hcl : (cube R).length = 3 * R.length := by simp [cube]; omega
  have hletters : ∀ x ∈ cube R, x = 2 ∨ x = 3 := by
    intro x hx
    simp only [cube, List.mem_append, or_assoc] at hx
    rcases hx with h | h | h <;> exact hR x h
  have hcube : EndsInCube (cube R) R.length := endsInCube_cube hne
  set S := (cube R).take m with hSdef
  set n := 3 * R.length - m with hndef
  have hS : ∀ x ∈ S, x = 2 ∨ x = 3 := fun x hx => hletters x (List.mem_of_mem_take hx)
  have hSlen : S.length = m := by simp [hSdef, hcl]; omega
  have hlen : (ext S n).length = 3 * R.length := by rw [hext, hcl]
  have halive : ∀ u ≤ n, curl (ext S u) ≠ 1 := by
    intro u hu
    rcases Nat.lt_or_ge u n with hlt | hge
    · obtain ⟨t, ht⟩ := ext_prefix S (show u + 1 ≤ n by omega)
      have hmem : curl (ext S u) ∈ cube R := by
        rw [← hext, ← ht]
        simp [ext]
      rcases hletters _ hmem with h2 | h3 <;> omega
    · obtain rfl : u = n := by omega
      rw [hext]
      have := three_le_curl_of_endsInCube hcube
      omega
  have := h S hS n (by rw [hlen, hSlen]; omega) halive R.length (by rw [hext]; exact hcube)
  omega

/-- Checked numerically (two implementations): `ladder621` builds its cube from 197 letters. -/
theorem ext_ladder621 : ext ((cube ladder621).take 197) (3 * 621 - 197) = cube ladder621 := by
  sorry

/-- Checked numerically: `ladder3384`, rotated by 2037, builds its cube from 3386 letters. -/
theorem ext_ladder3384 :
    ext ((cube (ladder3384.rotate 2037)).take 3386) (3 * 3384 - 3386) =
      cube (ladder3384.rotate 2037) := by
  sorry

/-- Checked numerically: `ladder18441`, rotated by 9531, builds its cube from 5816 letters. -/
theorem ext_ladder18441 :
    ext ((cube (ladder18441.rotate 9531)).take 5816) (3 * 18441 - 5816) =
      cube (ladder18441.rotate 9531) := by
  sorry

/-- Checked numerically: `ladder18441` is a self-generating necklace. -/
theorem ladder18441_selfGen : SelfGen ladder18441 := by
  sorry

theorem ladder18441_letters : ∀ x ∈ ladder18441, x = 2 ∨ x = 3 := by native_decide

theorem not_boundedCubes_18440 : ¬ BoundedCubes 18440 := by
  have h := not_boundedCubes_of_seed (R := ladder18441.rotate 9531) (m := 5816)
    (fun x hx => ladder18441_letters x (List.mem_rotate.1 hx))
    (by rw [ne_eq, List.rotate_eq_nil_iff, ← List.length_eq_zero_iff, ladder18441_length]; omega)
    (by rw [List.length_rotate, ladder18441_length]; norm_num)
    (by rw [List.length_rotate, ladder18441_length]; exact ext_ladder18441)
  rwa [List.length_rotate, ladder18441_length] at h

/-- **No uniform cube bound** (believed): far cube periods are unbounded over `{2,3}` starts, so
`cnc23_of_boundedCubes` has a false premise for every `P`.  Evidence: small seeds at every level
of one glue lineage through 18441 (`not_boundedCubes_18440`). -/
def NoUniformCubeBound : Prop := ∀ P, ¬ BoundedCubes P

/-! ### Why one orbit climbs only one level: the second brick needs the next level

An orbit that completes a necklace cube can only go on to the next ladder level by laying a second
cube glued after it.  Two tests at the 21 → 114 step (random `{2,3}` starts of length 20–40,
300,000 orbits; `scripts/gijswijt/ladder_glue.py`-style two-cube search; one-off probes):

* **Phase alone does not decide it (refuted: "phase lock").**  Only 4 of the 21 rotations of the
  period-21 necklace begin a self-generating two-cube child (rotations 2, 6, 12, 16, all of period
  114); from the orbit's own completed 621-cube no two-cube continuation self-generates at all
  (11,259 candidates; the rotation `ladder3384` uses finds exactly `ladder3384`, the control).  But
  random orbits complete far 21-cubes in every rotation, gluable ones included (rotation 12: 771
  cubes, 6: 314, 16: 196, 2: 16), and none of those orbits builds a longer necklace cube.  The
  climbing control (the `counter114` seed) lays its 21-cubes in rotations 16, 12, 16, 12.
* **The gap letter.**  In the child of rotation 12 (`secondBrick_gap` below), the letter 5 past the
  first 21-cube is a `2` whose only witness in the necklace is a square of period 114, the child's
  own period, starting 160 letters before that cube.  Without history the word from the cube's
  start has curling number 1 there.  Every random orbit with a gluable 21-cube in rotation 2, 6 or
  12 (1,101 cubes) follows the child exactly up to that letter and dies of curl 1 on it.  In
  rotation 16 the orbits write the child's whole period and then fail at the start of its second
  copy.  So in these children the second brick cannot be laid unless a full period of the next level is already in
  the history, which is one reading of why the 114-necklaces need seeds of about one period
  (116 and 170 letters).
* **Every ladder rung has a gap letter.**  Seed each ladder child with its first brick (the cube of the
  parent rotation it opens with) and run bare: the first failure is at offset 68 of `ladderWord 2`
  (0.60 periods), 347 of `ladderWord 3` (0.56) and 2037 of `ladder3384` (0.60), and in the
  necklace each of those letters has exactly one witness, a square of the child's own period
  (114, 621, 3384) reaching 160, 895, 4731 letters before the word's start.  Only the 21-necklace
  has no gap (its first brick, 12 letters, seeds its whole cube).  So a rung's gap letter is
  written only with the rung's previous period already in the history, or it is a start letter.
  The odd-level seeds are consistent with this: `ladderStart197` starts at the second parent cube
  and contains the gap letter rather than generating it.  Read as a law, an orbit reaches a rung
  only if that rung's gap letter lies in its start, which ties the reachable ladder period
  linearly to `|S|`.  That is a statement about ladder necklaces only; orbits using other
  structures are not covered (`ladder_gap`, numerical through 3384).
* **The gap is not a law of climbing (refuted for necklaces in general).**  The two-cube children
  that self-generate (`scripts/gijswijt/ladder_gaps.py`) were checked the same way.  The 114s from the 21,
  the 621s from the two 114s, and the 477s and 501s from the six SAT-enumerated 90s all have a gap
  letter whose only witness is the child's own period (0.54-0.60 periods in, or 1.04-1.08 for some
  decompositions).  But `glue ((ladderWord 2).rotate 59) 21`, a sibling of `ladderWord 3` with
  the same ladder parent, has none (`sibling621_noGap`): its first brick, the cube of a 114-rotation
  (342 letters), run bare writes the whole 621-cube and dies two letters later.  So a rung can be
  climbed from the parent's cube alone, with no letter of the new level in the start.  What survives
  is narrower: the ladder words' own rungs have gaps, and the gap-free climb still stops after one
  level.  The 90s, which are not two-cube children of the 21, have a gap after a 21-cube or
  13-cube brick witnessed only by period 90; after a 4-cube brick the gap is witnessed at period
  13, 21 or 90.
-/

/-- The rotation-12 child of the 21-necklace: the second brick's gap letter.  The child is a
self-generating necklace of period 114 opening with the cube of the 21-necklace (rotation 12); from
that cube's start, with no earlier history, the curling number five letters past the cube is 1,
while the necklace writes 2 there. -/
theorem secondBrick_gap :
    let N : List ℕ := [2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,2,3,2,3]
    let C := glue (N.rotate 8) 4
    C.length = 114 ∧ SelfGen C ∧ C.take 63 = cube (N.rotate 12) ∧
      curl (C.take 68) = 1 ∧ C.getD 68 0 = 2 := by
  native_decide

/-- The gap letter at two rungs: seeded with its first brick and run bare, `ladderWord 2` first
fails at offset 68 and `ladderWord 3` at offset 347 (the necklace-side witness of each is a square
of the word's own period; numerical, see the section docstring). -/
theorem ladder_gap :
    (∀ j ∈ List.range' 63 5, curl ((ladderWord 2).take j) = (ladderWord 2).getD j 0) ∧
      curl ((ladderWord 2).take 68) ≠ (ladderWord 2).getD 68 0 ∧
    (∀ j ∈ List.range' 342 5, curl ((ladderWord 3).take j) = (ladderWord 3).getD j 0) ∧
      curl ((ladderWord 3).take 347) ≠ (ladderWord 3).getD 347 0 := by
  native_decide

/-- A gap-free rung: the sibling of `ladderWord 3` glued from the 59-rotation of `ladderWord 2`. -/
def sibling621 : List ℕ := glue ((ladderWord 2).rotate 59) 21

/-- The sibling has period 621 and opens with its first brick, the cube of a 114-rotation. -/
theorem sibling621_brick :
    sibling621.length = 621 ∧ sibling621.take 342 = cube ((ladderWord 2).rotate 80) := by
  native_decide

/-- Checked numerically: `sibling621` is a self-generating necklace. -/
theorem sibling621_selfGen : SelfGen sibling621 := by
  sorry

/-- Checked numerically (two implementations): the first brick alone, run bare, writes the whole
cube of `sibling621` (the orbit then dies two letters later), so this rung has no gap letter. -/
theorem sibling621_noGap :
    ext ((cube sibling621).take 342) (3 * 621 - 342) = cube sibling621 := by
  sorry

end LeanFormalizations.Gijswijt
