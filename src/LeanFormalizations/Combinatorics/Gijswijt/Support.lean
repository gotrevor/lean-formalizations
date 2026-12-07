/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.BoundedCubes

/-!
# Support of far cubes: a 3 the run cannot explain needs a longer cube

Take a maximal run of period `p` (primitive root) in an alive `{2,3}` orbit, past the start, of
length at least `2p`.  Each later letter of the run is the curling number of everything before it.
Call such a letter *deficient* when it is `3` but the run alone has curling number `2`.  Then some
cube ends there and reaches back past the run's start, and Fine–Wilf (`List.HasPeriod.gcd`) plus
the maximality of the run force its period above `j − p`, where `j` is the run length so far
(`deficient_three_witness`).  In the third copy (`j ≥ 2p`) that period exceeds `p`.

So a cube whose root is not a self-generating necklace (`SelfGen`) has a strictly longer cube ending
inside its third copy.  Chains of such cubes climb in period and move back in time, so they end at
a necklace cube or at the start.

Data (`scripts/gijswijt/cube_support.py`).  Over 600,000 random starts (n = 20, 40, 80), no deficient 3
violates the bound.  Far cubes with non-necklace roots occur only at periods 1, 2, 3, 6, 7 and 10,
each with exactly one deficient 3.  Every far cube of period `≥ 4` in the orbits of
`ladderStart197` and `ladderStart294` (periods 4, 21, 114, 621) has a necklace root.
-/

namespace LeanFormalizations.Gijswijt

/-- Equal in-range `getD` values give equal `getElem?` values. -/
theorem getElem?_eq_of_getD {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l.getD i 0 = l.getD j 0) : l[i]? = l[j]? := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, h]

/-- A cube ending `H ++ X`, read inside `X`: positions of `X` in the last `2y` letters, at
least `y` into `X`, repeat at shift `y`. -/
theorem endsInCube_append_getD {H X : List ℕ} {y : ℕ} (h : EndsInCube (H ++ X) y) {i : ℕ}
    (hyi : y ≤ i) (hi : i < X.length) (hi2 : X.length - 2 * y ≤ i) :
    X.getD i 0 = X.getD (i - y) 0 := by
  have := h.2.2 (H.length + i) (by simp; omega) (by simp; omega)
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
    show H.length + i - H.length = i by omega,
    show H.length + i - y - H.length = i - y by omega] at this
  exact this

/-- If the cube ending `H ++ X` fits inside `X`, then `X` itself ends in that cube. -/
theorem endsInCube_of_append {H X : List ℕ} {y : ℕ} (h : EndsInCube (H ++ X) y)
    (hX : 3 * y ≤ X.length) : EndsInCube X y :=
  ⟨h.1, hX, fun t ht1 ht2 => endsInCube_append_getD h (by omega) ht2 (by omega)⟩

/-- **Witness lemma.**  Let `X` have period `p`, a primitive length-`p` prefix, and be maximal on
the left: the letter before it breaks the period.  A cube ending at the end of `H ++ X` that
reaches back into `H` has period `y` with `|X| < p + y`. -/
theorem cube_into_history_long {H X : List ℕ} {p y : ℕ} (hp : 0 < p)
    (hper : X.HasPeriod p)
    (hprim : ∀ d, 0 < d → d < p → d ∣ p → ¬ (X.take p).HasPeriod d)
    (hmax : H ≠ [] → H.getLast? ≠ X[p - 1]?)
    (hcube : EndsInCube (H ++ X) y) (hreach : X.length < 3 * y) :
    X.length < p + y := by
  by_contra hcon
  rw [Nat.not_lt] at hcon
  have hcube' : EndsInCube (H ++ X) y := hcube
  obtain ⟨hy, h3y, -⟩ := hcube
  -- `X` has period `y`
  have hpery : X.HasPeriod y := by
    rw [List.hasPeriod_iff_getElem?]
    intro i hi
    have := endsInCube_append_getD hcube' (i := i + y) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at this
    exact (getElem?_eq_of_getD (by omega) (by omega) this).symm
  -- Fine–Wilf
  have hg : 0 < Nat.gcd p y := Nat.gcd_pos_of_pos_left y hp
  have hgp : Nat.gcd p y ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p y)
  have hperg := hper.gcd hpery (by omega)
  rcases Nat.lt_or_ge (Nat.gcd p y) p with hlt | hge
  · exact hprim _ hg hlt (Nat.gcd_dvd_left p y)
      (hperg.infix (List.take_prefix p X).isInfix)
  have hpy : p ∣ y := by
    have : Nat.gcd p y = p := le_antisymm hgp hge
    rw [← this]; exact Nat.gcd_dvd_right p y
  have hpley : p ≤ y := Nat.le_of_dvd hy hpy
  have hHne : H ≠ [] := by
    intro hH; subst hH; simp at h3y; omega
  have hH : 0 < H.length := List.length_pos_of_ne_nil hHne
  -- the letter before `X` equals `X[y - 1]`
  have hc := hcube'.2.2 (H.length - 1 + y) (by simp; omega) (by simp; omega)
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
    show H.length - 1 + y - H.length = y - 1 by omega,
    show H.length - 1 + y - y = H.length - 1 by omega] at hc
  have hlast : H.getLast? = X[y - 1]? := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hc
    rw [hc]
  have hmod : (y - 1) % p = (p - 1) % p := by
    have h1 : (y - 1) + 1 ≡ (p - 1) + 1 [MOD p] := by
      rw [Nat.sub_add_cancel hy, Nat.sub_add_cancel hp]
      exact (Nat.modEq_zero_iff_dvd.2 hpy).trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl p)).symm
    exact Nat.ModEq.add_right_cancel' 1 h1
  have e1 := (List.hasPeriod_iff_forall_getElem?_mod.1 hper) (y - 1) (by omega)
  have e2 := (List.hasPeriod_iff_forall_getElem?_mod.1 hper) (p - 1) (by omega)
  rw [hmod, ← e2] at e1
  exact hmax hHne (hlast.trans e1)

/-- **Deficient 3s are witnessed by longer cubes.**  If the run `X` alone has curling number
below 3 but `H ++ X` has curling number at least 3, then `H ++ X` ends in a cube of period `y` with
`|X| < p + y`. -/
theorem deficient_three_witness {H X : List ℕ} {p : ℕ} (hp : 0 < p)
    (hper : X.HasPeriod p)
    (hprim : ∀ d, 0 < d → d < p → d ∣ p → ¬ (X.take p).HasPeriod d)
    (hmax : H ≠ [] → H.getLast? ≠ X[p - 1]?)
    (h3 : 3 ≤ curl (H ++ X)) (h2 : curl X < 3) :
    ∃ y, EndsInCube (H ++ X) y ∧ X.length < p + y := by
  have hne : H ++ X ≠ [] := by
    intro he
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he
    simp at h3; omega
  obtain ⟨y, hy⟩ := exists_endsInCube hne h3
  refine ⟨y, hy, ?_⟩
  rcases Nat.lt_or_ge X.length (3 * y) with hlt | hge
  · exact cube_into_history_long hp hper hprim hmax hy hlt
  · have := three_le_curl_of_endsInCube (endsInCube_of_append hy hge)
    omega

/-! ### The necklace tree does not realise Conjecture 22's open case

`no_reduced_configuration` (Rotten.lean) needs a later `2`-event `2 :: V[:M] = R³` whose orbit word
begins with a `3`-event `Y'3Y'3Y'` of period `q < p/2`, with the start inside that prefix
(`2q ≤ |S| ≤ 3q − 1`).  Read off a necklace rotation `R`: `R` starts with `2` and `(R³).tail`
begins with a `q`-run of length `3q − 1` whose `q`-th letter is `3` (`reducedShape`).  For
`q ≥ 4` no rotation of the 21-, 114- or 621-necklaces has this shape (`ladder_no_reducedShape`):
every parent-cube run in the tree is preceded by a `3`, not a `2`.  The matches at `q ≤ 3` (315 of
them over all known necklaces to 621, `compute`-scan) need seeds of at least 111 letters, far above
`3q − 1`.  So the ladder is consistent with Conjecture 22, and the asymmetry it shows (cubes are
entered after a `3`) is the one the open case needs. -/

/-- The reduced configuration's shape on a rotation `R`, at period `q`. -/
def reducedShape (R : List ℕ) (q : ℕ) : Bool :=
  R.head? == some 2 && (cube R).tail.getD (q - 1) 0 == 3 &&
    (List.range (2 * q - 1)).all fun t => (cube R).tail.getD t 0 == (cube R).tail.getD (t + q) 0

theorem ladder_no_reducedShape :
    (∀ r < 21, ∀ q < 11, 4 ≤ q → reducedShape ((ladderWord 1).rotate r) q = false) ∧
    (∀ r < 114, ∀ q < 57, 4 ≤ q → reducedShape (counter114.rotate r) q = false) ∧
    (∀ r < 621, ∀ q < 311, 4 ≤ q → reducedShape (ladder621.rotate r) q = false) := by
  native_decide

/-- The check has teeth: the shape does occur at `q = 2` and `q = 3`. -/
theorem ladder621_reducedShape_small :
    reducedShape ladder621 2 = true ∧ reducedShape (ladder621.rotate 9) 3 = true := by
  native_decide

/-- **Necklace runs are entered after a `3`** (believed; `scripts/gijswijt/run_entry.py`).  In an alive
`{2,3}` orbit, past the start, a left-maximal run of period `q` and length `≥ 3q − 1` whose root is
a self-generating necklace is preceded by a `3`.  Evidence: over 120,000 random orbits and the
ladder starts, all 9,056 far runs at necklace periods (4, 21, 114, 621) follow a `3`, and all
runs at the non-necklace periods 2, 3, 6, 7, 10 follow a `2`.  Conjecture 22's open case needs a
`q`-run in the orientation of the second kind, so this is a candidate route to
`no_reduced_configuration`. -/
def NecklaceRunEntry : Prop :=
  ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ∀ n s q, (∀ u ≤ n, curl (ext S u) ≠ 1) →
    S.length ≤ s → 0 < s → 0 < q → s + 3 * q - 1 ≤ (ext S n).length →
    (((ext S n).drop s).take (3 * q - 1)).HasPeriod q →
    (ext S n).getD (s - 1) 0 ≠ (ext S n).getD (s - 1 + q) 0 →
    SelfGen (((ext S n).drop s).take q) →
    (ext S n).getD (s - 1) 0 = 3

/-! ### Entering a necklace run after a `2` fails locally

History can only raise a curling number (`curl_le_of_suffix`).  So if the bare word
`W = 2 :: (Y³ minus its last letter)` already has, at some generated position, a curling number
above the letter it holds, then no alive orbit contains `W` past its start (`no_entry_of_contra`).
For every rotation `Y` ending in `3` of every known necklace (periods 1–621,
`scripts/gijswijt/run_entry.py` style scan), such a position exists, and the latest first one sits at
exactly three parent periods: 3, 12, 12, 63, 63, 342 for the necklaces of period 4, 13, 21, 90,
114, 621.  So the failure is recursive: a `2` in front of a necklace run puts a `2` in front of its
first parent cube.  That suggests an induction over the glue tree for `NecklaceRunEntry`. -/

/-- The bare word for a run of root `Y` entered after a `2`. -/
def entryWord (Y : List ℕ) : List ℕ := 2 :: (cube Y).take (3 * Y.length - 1)

/-- Some generated position of `entryWord Y` has curling number above its letter. -/
def entryContra (Y : List ℕ) : Bool :=
  (List.range (entryWord Y).length).any fun i =>
    1 ≤ i && decide ((entryWord Y).getD i 0 < curl ((entryWord Y).take i))

/-- **A local contradiction forbids the word in any alive orbit past the start.**  If
`ext S n` contains `entryWord Y` starting at `t` with `|S| ≤ t + 1` (every letter after the
leading `2` generated), and `entryContra Y`, the orbit is not as assumed. -/
theorem no_entry_of_contra {S : List ℕ} {n t : ℕ} {Y : List ℕ} (hY : entryContra Y = true)
    (ht : S.length ≤ t + 1) (hlen : t + (entryWord Y).length ≤ (ext S n).length)
    (hW : ((ext S n).drop t).take (entryWord Y).length = entryWord Y) : False := by
  unfold entryContra at hY
  rw [List.any_eq_true] at hY
  obtain ⟨i, hi, hcond⟩ := hY
  rw [List.mem_range] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨h1, hlt⟩ := hcond
  have hVlen : t + i < (ext S n).length := by omega
  have hWi : (entryWord Y).getD i 0 = (ext S n).getD (t + i) 0 := by
    rw [← hW]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hgen := ext_getD_generated S (s := n) (j := t + i) (by omega) hVlen
  have htake : (entryWord Y).take i = ((ext S n).drop t).take i := by
    rw [← hW, List.take_take, min_eq_left hi.le]
  have hsuf : (entryWord Y).take i <:+ (ext S n).take (t + i) := by
    rw [htake, List.take_add]
    exact List.suffix_append _ _
  have hne : (entryWord Y).take i ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    omega
  have hle := curl_le_of_suffix hsuf hne
  rw [hWi, hgen] at hlt
  exact absurd hle (Nat.not_le.2 hlt)

/-- Checked: every rotation ending in `3` of the period-4, 21 and both period-114 necklaces has a
local contradiction when entered after a `2`. -/
theorem entryContra_known :
    (∀ r < 4, ([2,2,2,3].rotate r).getLast? = some 3 → entryContra ([2,2,2,3].rotate r) = true) ∧
    (∀ r < 21, ((ladderWord 1).rotate r).getLast? = some 3 →
      entryContra ((ladderWord 1).rotate r) = true) ∧
    (∀ r < 114, (counter114.rotate r).getLast? = some 3 → entryContra (counter114.rotate r) = true) ∧
    (∀ r < 114, ((ladderWord 2).rotate r).getLast? = some 3 →
      entryContra ((ladderWord 2).rotate r) = true) := by
  native_decide

/-- The check has teeth: the non-necklace root `2232223`, which random orbits do enter after a
`2` (start `23232233232323222322`, position 57), has no local contradiction. -/
theorem entryContra_period7 : entryContra [2,2,3,2,2,2,3] = false := by
  native_decide

/-- The cube of the length-`q` prefix of a `q`-periodic word agrees with the word. -/
theorem getElem?_cube_of_hasPeriod {E : List ℕ} {q : ℕ} (hq : 0 < q) (hE : E.HasPeriod q)
    (hqE : q ≤ E.length) {k : ℕ} (hk : k < E.length) (hk3 : k < 3 * q) :
    (cube (E.take q))[k]? = E[k]? := by
  have hY : (E.take q).length = q := by simp; omega
  have hrep : (List.replicate 3 (E.take q)).flatten = cube (E.take q) := by
    simp [cube, List.replicate_succ, List.append_assoc]
  have hcube : (cube (E.take q)).HasPeriod q := by
    have := hasPeriod_flatten_replicate (E.take q) 3
    rwa [hY, hrep] at this
  have hcl : (cube (E.take q)).length = 3 * q := by
    simp only [cube, List.length_append, hY]; omega
  rw [(List.hasPeriod_iff_forall_getElem?_mod.1 hcube) k (by omega),
    (List.hasPeriod_iff_forall_getElem?_mod.1 hE) k hk]
  have hm : k % q < q := Nat.mod_lt _ hq
  simp only [cube]
  rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hm]

/-- **Conjecture 22's open case, when the later period reaches past the start, needs a root with
no local entry contradiction.**  In the reduced configuration the later `2`-event gives the orbit
period `p`, so at position `p − 1` it reads `2 Y'3Y'3Y'` = `entryWord (Y'3)`.  With `|S| ≤ p`
every letter after that `2` is generated, so `no_entry_of_contra` applies.  Data
(`scripts/gijswijt/c22_entry.py`): of the 3-event roots with `q ≤ 20`, only about 2% survive (7,002 of
368,571 at `q = 20`). -/
theorem reduced_entry_free {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s q s' p : ℕ}
    (hss : s < s') (h₃ : AliveSeamEvent S 3 s) (hw₃ : SeamEventWith S 3 s q 3)
    (hq : 2 * q ≤ S.length) (h₂ : AliveSeamEvent S 2 s') (hw₂ : SeamEventWith S 2 s' p 3)
    (hp : 2 * q < p) (hpS : S.length ≤ p) :
    entryContra ((ext S s).take q) = false := by
  obtain ⟨-, hperE, -⟩ := seamEvent_unpack hw₃
  obtain ⟨-, hperV, hV2⟩ := seamEvent_unpack hw₂
  obtain ⟨hq0, hlenE, -, -⟩ := hw₃
  obtain ⟨hp0, hlenV, -, -⟩ := hw₂
  obtain ⟨T, hT⟩ := ext_prefix S hss.le
  have hYlen : ((ext S s).take q).length = q := by simp; omega
  have hWlen : (entryWord ((ext S s).take q)).length = 3 * q := by
    simp only [entryWord, cube, List.length_cons, List.length_take, List.length_append, hYlen]
    omega
  cases hc : entryContra ((ext S s).take q)
  · rfl
  exfalso
  have hVlen : (ext S s').length = (ext S s).length + T.length := by
    rw [← hT, List.length_append]
  refine no_entry_of_contra (S := S) (n := s') (t := p - 1) hc (by omega)
    (by rw [hWlen]; omega) ?_
  rw [hWlen]
  apply List.ext_getElem?
  intro i
  rcases i with _ | j
  · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero, hV2]
    simp [entryWord]
  · simp only [entryWord, List.getElem?_cons_succ, hYlen]
    by_cases hj : j + 1 < 3 * q
    · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show p - 1 + (j + 1) = j + p by omega,
        ← (List.hasPeriod_iff_getElem?.1 hperV) j (by omega), ← hT,
        List.getElem?_append_left (by omega)]
      exact (getElem?_cube_of_hasPeriod hq0 hperE (by omega) (by omega) (by omega)).symm
    · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]

/-- `entryContra` restricted to positions `≥ k`. -/
def entryContraFrom (Y : List ℕ) (k : ℕ) : Bool :=
  (List.range (entryWord Y).length).any fun i =>
    k ≤ i && 1 ≤ i && decide ((entryWord Y).getD i 0 < curl ((entryWord Y).take i))

/-- `no_entry_of_contra` when only the letters from position `k` of the window on are known to be
generated. -/
theorem no_entry_of_contraFrom {S : List ℕ} {n t k : ℕ} {Y : List ℕ}
    (hY : entryContraFrom Y k = true) (ht : S.length ≤ t + k)
    (hlen : t + (entryWord Y).length ≤ (ext S n).length)
    (hW : ((ext S n).drop t).take (entryWord Y).length = entryWord Y) : False := by
  unfold entryContraFrom at hY
  rw [List.any_eq_true] at hY
  obtain ⟨i, hi, hcond⟩ := hY
  rw [List.mem_range] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨hk, h1⟩, hlt⟩ := hcond
  have hVlen : t + i < (ext S n).length := by omega
  have hWi : (entryWord Y).getD i 0 = (ext S n).getD (t + i) 0 := by
    rw [← hW]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hgen := ext_getD_generated S (s := n) (j := t + i) (by omega) hVlen
  have htake : (entryWord Y).take i = ((ext S n).drop t).take i := by
    rw [← hW, List.take_take, min_eq_left hi.le]
  have hsuf : (entryWord Y).take i <:+ (ext S n).take (t + i) := by
    rw [htake, List.take_add]
    exact List.suffix_append _ _
  have hne : (entryWord Y).take i ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    omega
  have hle := curl_le_of_suffix hsuf hne
  rw [hWi, hgen] at hlt
  exact absurd hle (Nat.not_le.2 hlt)

/-- **Conjecture 22's whole open case needs a root with no late entry contradiction.**  As in
`reduced_entry_free`, but without `|S| ≤ p`: the window starts at `p − 1`, and since
`|S| ≤ 3q − 1 ≤ p + q − 2`, its letters from position `q − 1` on are generated.  Data
(`scripts/gijswijt/c22_entry.py 20 late`): 8,554 of 368,571 roots survive at `q = 20` (2.3%). -/
theorem reduced_entry_free_late {S : List ℕ} {s q s' p : ℕ}
    (hss : s < s') (hw₃ : SeamEventWith S 3 s q 3) (hw₂ : SeamEventWith S 2 s' p 3)
    (hp : 2 * q < p) :
    entryContraFrom ((ext S s).take q) (q - 1) = false := by
  obtain ⟨-, hperE, -⟩ := seamEvent_unpack hw₃
  obtain ⟨-, hperV, hV2⟩ := seamEvent_unpack hw₂
  obtain ⟨hq0, hlenE, -, -⟩ := hw₃
  obtain ⟨hp0, hlenV, -, -⟩ := hw₂
  have hSE : S.length ≤ (ext S s).length := by rw [length_ext]; omega
  obtain ⟨T, hT⟩ := ext_prefix S hss.le
  have hYlen : ((ext S s).take q).length = q := by simp; omega
  have hWlen : (entryWord ((ext S s).take q)).length = 3 * q := by
    simp only [entryWord, cube, List.length_cons, List.length_take, List.length_append, hYlen]
    omega
  cases hc : entryContraFrom ((ext S s).take q) (q - 1)
  · rfl
  exfalso
  have hVlen : (ext S s').length = (ext S s).length + T.length := by
    rw [← hT, List.length_append]
  refine no_entry_of_contraFrom (S := S) (n := s') (t := p - 1) hc (by omega)
    (by rw [hWlen]; omega) ?_
  rw [hWlen]
  apply List.ext_getElem?
  intro i
  rcases i with _ | j
  · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero, hV2]
    simp [entryWord]
  · simp only [entryWord, List.getElem?_cons_succ, hYlen]
    by_cases hj : j + 1 < 3 * q
    · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show p - 1 + (j + 1) = j + p by omega,
        ← (List.hasPeriod_iff_getElem?.1 hperV) j (by omega), ← hT,
        List.getElem?_append_left (by omega)]
      exact (getElem?_cube_of_hasPeriod hq0 hperE (by omega) (by omega) (by omega)).symm
    · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]

/-- **The bare root of a `3`-event curls at most `2`.**  `ext S s = Y'3Y'3Y'` with
`Y' = (ext S s).take (q − 1)`, so `Y'` is a suffix of `ext S s`, and `curl (ext S s) < 3`.  So the
cube witnessing any generated `3` that follows a copy of `Y'` cannot lie inside `Y'`; it must cross
the separator. -/
theorem reduced_bare_root_curl_le_two {S : List ℕ} {s q : ℕ} (hw₃ : SeamEventWith S 3 s q 3) :
    curl ((ext S s).take (q - 1)) ≤ 2 := by
  have hcurl := curl_add_one_of_seamEventWith hw₃
  obtain ⟨-, hperE, -⟩ := seamEvent_unpack hw₃
  obtain ⟨hq0, hlenE, -, -⟩ := hw₃
  by_cases hne : (ext S s).take (q - 1) = []
  · rw [hne]
    have : curl ([] : List ℕ) = 1 := rfl
    omega
  · have hdrop : (ext S s).take (q - 1) = (ext S s).drop (2 * q) := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < q - 1
      · rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
          (List.hasPeriod_iff_getElem?.1 hperE) i (by omega),
          (List.hasPeriod_iff_getElem?.1 hperE) (i + q) (by omega)]
        congr 1
        omega
      · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    have hsuf : (ext S s).take (q - 1) <:+ ext S s := by
      rw [hdrop]
      exact List.drop_suffix _ _
    have := curl_le_of_suffix hsuf hne
    omega

/-- **Both separators of the `3`-event are copied, as generated `3`s, into the `2`-event's second
period.**  In the reduced configuration both `3`-separators of the `3`-event (positions `q − 1`
and `2q − 1`) lie in the start (`hq`), so carry no orbit constraint.  The `2`-event has period
`p > 2q` and `|S| ≤ 3q − 1 ≤ p + q − 1`, so their copies at `p + q − 1` and `p + 2q − 1` are
generated letters, entered after the separator `2` at `p − 1`.  This is where any support or
descent argument must grip. -/
theorem reduced_second_copy_threes {S : List ℕ} {s q s' p : ℕ}
    (hss : s < s') (hw₃ : SeamEventWith S 3 s q 3) (hw₂ : SeamEventWith S 2 s' p 3)
    (hp : 2 * q < p) :
    S.length ≤ p + q - 1 ∧ (ext S s').getD (p + q - 1) 0 = 3 ∧
      (ext S s').getD (p + 2 * q - 1) 0 = 3 := by
  obtain ⟨-, hperE, hE3⟩ := seamEvent_unpack hw₃
  obtain ⟨-, hperV, -⟩ := seamEvent_unpack hw₂
  obtain ⟨hq0, hlenE, -, -⟩ := hw₃
  obtain ⟨hp0, hlenV, -, -⟩ := hw₂
  have hSE : S.length ≤ (ext S s).length := by rw [length_ext]; omega
  obtain ⟨T, hT⟩ := ext_prefix S hss.le
  have hVlen : (ext S s').length = (ext S s).length + T.length := by
    rw [← hT, List.length_append]
  -- `V[j + p] = V[j] = E[j]` for `j < |E|`, `j + p < |V|`.
  have hcopy : ∀ j, j < (ext S s).length → j < 2 * p - 1 →
      (ext S s')[j + p]? = (ext S s)[j]? := by
    intro j hj hjp
    rw [← (List.hasPeriod_iff_getElem?.1 hperV) j (by omega), ← hT,
      List.getElem?_append_left hj]
  have hE3' : (ext S s)[2 * q - 1]? = some 3 := by
    rw [show 2 * q - 1 = (q - 1) + q by omega,
      ← (List.hasPeriod_iff_getElem?.1 hperE) (q - 1) (by omega), hE3]
  refine ⟨by omega, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, show p + q - 1 = (q - 1) + p by omega,
      hcopy _ (by omega) (by omega), hE3]
    rfl
  · rw [List.getD_eq_getElem?_getD, show p + 2 * q - 1 = (2 * q - 1) + p by omega,
      hcopy _ (by omega) (by omega), hE3']
    rfl

/-- **Any `2 Y'3Y'` needs long support.**  Let `E = ext S s = Y'3Y'3Y'` be a `3`-event of
period `q`.  If a list `W` has a `2` at `m − 1` followed by `Y'3Y' = E.take (2q − 1)`, then any
cube ending right after that copy has period `r > q`.  Period `q` fails at the `2` (`3 ≠ 2`); a
shorter period would put a cube (directly, or through Fine–Wilf at `gcd r q`) inside `Y'3Y'`, a
suffix of `E`, against `curl E < 3`.  This applies to every generated `3` following `2 Y'3Y'`
anywhere in an orbit (a generated `3` gives `EndsInCube` via the letter/cube lemmas), for example
a return of `2E` in the orbit of `E`. -/
theorem after_two_root_witness_gt {S W : List ℕ} {s q m r : ℕ} (hw₃ : SeamEventWith S 3 s q 3)
    (hm : 0 < m) (h2 : W.getD (m - 1) 0 = 2)
    (hcopy : ∀ k < 2 * q - 1, W.getD (m + k) 0 = (ext S s).getD k 0)
    (hlen : m + 2 * q - 1 ≤ W.length)
    (hcube : EndsInCube (W.take (m + 2 * q - 1)) r) : q < r := by
  have hcurl := curl_add_one_of_seamEventWith hw₃
  obtain ⟨-, hperE, hE3⟩ := seamEvent_unpack hw₃
  obtain ⟨hq0, hlenE, -, -⟩ := hw₃
  have hWlen : (W.take (m + 2 * q - 1)).length = m + 2 * q - 1 := by simp; omega
  have hXlen : ((ext S s).take (2 * q - 1)).length = 2 * q - 1 := by simp; omega
  have hW' : ∀ i, i < m + 2 * q - 1 → (W.take (m + 2 * q - 1)).getD i 0 = W.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  -- the window splits as `W[:m] ++ Y'3Y'`
  have hWX : W.take (m + 2 * q - 1) =
      (W.take (m + 2 * q - 1)).take m ++ (ext S s).take (2 * q - 1) := by
    conv_lhs => rw [← List.take_append_drop m (W.take (m + 2 * q - 1))]
    congr 1
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 2 * q - 1
    · have h := hcopy j hj
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
      rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hj,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), h]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  -- `Y'3Y'` is a suffix of `ext S s = Y'3Y'3Y'`, so it curls below `3`
  have hXsuf : (ext S s).take (2 * q - 1) <:+ ext S s := by
    have hdrop : (ext S s).take (2 * q - 1) = (ext S s).drop q := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 2 * q - 1
      · rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
          (List.hasPeriod_iff_getElem?.1 hperE) i (by omega), Nat.add_comm]
      · rw [List.getElem?_take_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rw [hdrop]
    exact List.drop_suffix _ _
  have hXne : (ext S s).take (2 * q - 1) ≠ [] := by
    intro h; rw [h, List.length_nil] at hXlen; omega
  have hXcurl := curl_le_of_suffix hXsuf hXne
  by_contra hrq
  rw [Nat.not_lt] at hrq
  obtain ⟨hr0, -, hcmp⟩ := id hcube
  rcases Nat.lt_or_ge r q with hlt | hge
  · have hcube' := hcube
    rw [hWX] at hcube'
    rcases le_or_gt (3 * r) (2 * q - 1) with hfit | hbig
    · have := three_le_curl_of_endsInCube (endsInCube_of_append hcube' (by omega))
      omega
    · -- the cube's comparisons cover all of `Y'3Y'`: period `r` there, and period `q`
      have hperXr : ((ext S s).take (2 * q - 1)).HasPeriod r := by
        rw [List.hasPeriod_iff_getElem?]
        intro i hi
        have := endsInCube_append_getD hcube' (i := i + r) (by omega) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at this
        exact (getElem?_eq_of_getD (by omega) (by omega) this).symm
      have hperXq : ((ext S s).take (2 * q - 1)).HasPeriod q :=
        hperE.infix (List.take_prefix _ _).isInfix
      have hg0 : 0 < Nat.gcd r q := Nat.gcd_pos_of_pos_left q hr0
      have hgr : Nat.gcd r q ≤ r := Nat.gcd_le_left q hr0
      have hperg := hperXr.gcd hperXq (by omega)
      -- `gcd r q` is a proper divisor of `q`, so at most `q / 2`
      have hg2 : 2 * Nat.gcd r q ≤ q := by
        obtain ⟨k, hk⟩ := Nat.gcd_dvd_right r q
        have hgq : Nat.gcd r q < q := by omega
        generalize Nat.gcd r q = g at hk hgq ⊢
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
      have hXg : EndsInCube ((ext S s).take (2 * q - 1)) (Nat.gcd r q) := by
        refine ⟨hg0, by omega, fun t ht1 ht2 => ?_⟩
        have := (List.hasPeriod_iff_getElem?.1 hperg) (t - Nat.gcd r q) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
      have := three_le_curl_of_endsInCube hXg
      omega
  · -- period `q`: the copied separator `3` at `m + q − 1` meets the `2` at `m − 1`
    have h := hcmp (m + (q - 1)) (by omega) (by omega)
    rw [show m + (q - 1) - r = m - 1 by omega, hW' _ (by omega), hW' _ (by omega), h2,
      hcopy _ (by omega), List.getD_eq_getElem?_getD, hE3] at h
    simp at h

/-- **A short witness after `2 Y'3Y'` pins the bare root.**  In the setting of
`after_two_root_witness_gt`, a cube of period `r < 2q` (so `q < r`) gives `Y' = (ext S s).take
(q − 1)` period `r − q`, with `Y'[r − q − 1] = 2` (the cube copies the `2` at `m − 1`) and
`3(r − q) > q − 1` (else `Y'` ends in a cube, against `reduced_bare_root_curl_le_two`). -/
theorem after_two_root_short_witness {S W : List ℕ} {s q m r : ℕ} (hw₃ : SeamEventWith S 3 s q 3)
    (hm : 0 < m) (h2 : W.getD (m - 1) 0 = 2)
    (hcopy : ∀ k < 2 * q - 1, W.getD (m + k) 0 = (ext S s).getD k 0)
    (hlen : m + 2 * q - 1 ≤ W.length)
    (hcube : EndsInCube (W.take (m + 2 * q - 1)) r) (hr : r < 2 * q) :
    (∀ j, r - q ≤ j → j < q - 1 →
        ((ext S s).take (q - 1)).getD j 0 = ((ext S s).take (q - 1)).getD (j - (r - q)) 0) ∧
      ((ext S s).take (q - 1)).getD (r - q - 1) 0 = 2 ∧ q - 1 < 3 * (r - q) := by
  have hqr := after_two_root_witness_gt hw₃ hm h2 hcopy hlen hcube
  have hY2 := reduced_bare_root_curl_le_two hw₃
  obtain ⟨-, hperE, -⟩ := seamEvent_unpack hw₃
  obtain ⟨hq0, hlenE, -, -⟩ := hw₃
  have hWlen : (W.take (m + 2 * q - 1)).length = m + 2 * q - 1 := by simp; omega
  have hYlen : ((ext S s).take (q - 1)).length = q - 1 := by simp; omega
  obtain ⟨-, -, hcmp⟩ := hcube
  rw [hWlen] at hcmp
  have hW' : ∀ i, i < m + 2 * q - 1 → (W.take (m + 2 * q - 1)).getD i 0 = W.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  -- the window past `m − 1` reads `Y'3Y'`, the start of `ext S s`
  have hWE : ∀ k, k < 2 * q - 1 → (W.take (m + 2 * q - 1)).getD (m + k) 0 = (ext S s).getD k 0 :=
    fun k hk => by rw [hW' _ (by omega), hcopy k hk]
  have hEper : ∀ j, j + q < (ext S s).length →
      (ext S s).getD (j + q) 0 = (ext S s).getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      ← (List.hasPeriod_iff_getElem?.1 hperE) j (by omega)]
  have hY : ∀ j, j < q - 1 → ((ext S s).take (q - 1)).getD j 0 = (ext S s).getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  -- period `r − q` on `Y'`, from the cube's comparisons at `m + q + j`
  have hper : ∀ j, r - q ≤ j → j < q - 1 →
      ((ext S s).take (q - 1)).getD j 0 = ((ext S s).take (q - 1)).getD (j - (r - q)) 0 := by
    intro j hj1 hj2
    have h := hcmp (m + (j + q)) (by omega) (by omega)
    rw [show m + (j + q) - r = m + (j - (r - q)) by omega, hWE _ (by omega), hWE _ (by omega),
      hEper j (by omega)] at h
    rw [hY j hj2, hY _ (by omega)]
    exact h
  refine ⟨hper, ?_, ?_⟩
  · -- the separator `2` at `m − 1`, copied to `m + r − 1`
    have h := hcmp (m + (r - 1)) (by omega) (by omega)
    rw [show m + (r - 1) - r = m - 1 by omega, hWE _ (by omega), hW' _ (by omega), h2] at h
    rw [hY _ (by omega), ← hEper (r - q - 1) (by omega), show r - q - 1 + q = r - 1 by omega]
    exact h
  · by_contra h3
    have hcubeY : EndsInCube ((ext S s).take (q - 1)) (r - q) :=
      ⟨by omega, by omega, fun t ht1 ht2 => hper t (by omega) (by omega)⟩
    have := three_le_curl_of_endsInCube hcubeY
    omega

/-- **The `2`-event's second period opens with `2 Y'3Y'`.**  In `V = ext S s'` the separator `2`
sits at `p − 1` and the next `2q − 1` letters copy `Y'3Y' = (ext S s).take (2q − 1)`: the
hypotheses of `after_two_root_witness_gt` at `W = V`, `m = p`. -/
theorem reduced_second_copy_after_two {S : List ℕ} {s q s' p : ℕ}
    (hss : s < s') (hw₃ : SeamEventWith S 3 s q 3) (hw₂ : SeamEventWith S 2 s' p 3)
    (hp : 2 * q < p) :
    0 < p ∧ (ext S s').getD (p - 1) 0 = 2 ∧
      (∀ k < 2 * q - 1, (ext S s').getD (p + k) 0 = (ext S s).getD k 0) ∧
      p + 2 * q - 1 ≤ (ext S s').length := by
  obtain ⟨-, hperV, hV2⟩ := seamEvent_unpack hw₂
  obtain ⟨hq0, hlenE, -, -⟩ := hw₃
  obtain ⟨hp0, hlenV, -, -⟩ := hw₂
  obtain ⟨T, hT⟩ := ext_prefix S hss.le
  have hVlen : (ext S s').length = (ext S s).length + T.length := by
    rw [← hT, List.length_append]
  refine ⟨hp0, by rw [List.getD_eq_getElem?_getD, hV2]; rfl, fun k hk => ?_, by omega⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, show p + k = k + p by omega,
    ← (List.hasPeriod_iff_getElem?.1 hperV) k (by omega), ← hT,
    List.getElem?_append_left (by omega)]

/-- **The copied second separator needs a cube longer than the `3`-event's period.**  The
generated `3` at `p + 2q − 1` (copy of the second `3`-separator) is supported only by a cube of
period `r > q`, which crosses the separator `2` at `p − 1` and reaches `3r − 2q > q` letters back
into the orbit before it.  The case `W = ext S s'`, `m = p` of `after_two_root_witness_gt`. -/
theorem reduced_second_copy_witness_gt {S : List ℕ} {s q s' p r : ℕ}
    (hss : s < s') (hw₃ : SeamEventWith S 3 s q 3) (hw₂ : SeamEventWith S 2 s' p 3)
    (hp : 2 * q < p) (hcube : EndsInCube ((ext S s').take (p + 2 * q - 1)) r) : q < r := by
  obtain ⟨hp0, h2, hcopy, hlen⟩ := reduced_second_copy_after_two hss hw₃ hw₂ hp
  exact after_two_root_witness_gt hw₃ hp0 h2 hcopy hlen hcube

/-- **A second-copy witness shorter than `2q` pins the bare root.**  If the cube supporting the
generated `3` at `p + 2q − 1` has period `r < 2q` (so `q < r` by
`reduced_second_copy_witness_gt`), then `Y' = (ext S s).take (q − 1)` has period `r − q`, with
`Y'[r − q − 1] = 2` (the cube copies the separator `2` at `p − 1`) and `3(r − q) > q − 1` (else
`Y'` ends in a cube, against `reduced_bare_root_curl_le_two`).  `scripts/gijswijt/c22_entry.py witness`
counts late survivors admitting no such `r − q` (641 of 3,156 at `q = 18`); those need support
of period `≥ 2q`.  The case `W = ext S s'`, `m = p` of `after_two_root_short_witness`. -/
theorem reduced_second_copy_short_witness {S : List ℕ} {s q s' p r : ℕ}
    (hss : s < s') (hw₃ : SeamEventWith S 3 s q 3) (hw₂ : SeamEventWith S 2 s' p 3)
    (hp : 2 * q < p) (hcube : EndsInCube ((ext S s').take (p + 2 * q - 1)) r) (hr : r < 2 * q) :
    (∀ j, r - q ≤ j → j < q - 1 →
        ((ext S s).take (q - 1)).getD j 0 = ((ext S s).take (q - 1)).getD (j - (r - q)) 0) ∧
      ((ext S s).take (q - 1)).getD (r - q - 1) 0 = 2 ∧ q - 1 < 3 * (r - q) := by
  obtain ⟨hp0, h2, hcopy, hlen⟩ := reduced_second_copy_after_two hss hw₃ hw₂ hp
  exact after_two_root_short_witness hw₃ hp0 h2 hcopy hlen hcube hr

/-! ### The generated second separator

In the reduced configuration the `2`-event's second period opens, at `p − 1`, with the word
`2 Y'3Y' 3` (`reduced_second_copy_after_two`, `reduced_second_copy_threes`), where `Y'` is the root
of the `3`-event (`curl (Y'3Y'3Y') ≤ 2`), the start has at most `|ext S s| = 3q − 1` letters, and
`p − 1 ≥ 2q`.  So one believed Prop, `ShortStartSecondSeparatorFree`, gives
`no_reduced_configuration` for `q ≥ 4` (`no_reduced_configuration_of_secondSeparator`).  The short
start is essential: forbidding `2Y'3Y'3` with arbitrary history is false at `q = 4`, both when the
start runs through `2Y'` (`late_second_separator_counterexample`) and when the `2` is generated
after a 44-letter start (`tight_second_separator_counterexample`). -/

/-- **A short start never opens `2Y'3Y'3`** (believed; exhaustive for `4 ≤ q ≤ 13`).  Let `Y'`
be a `3`-event root (`curl (Y'3Y'3Y') ≤ 2`) with `q = |Y'| + 1 ≥ 4`.  An alive orbit of a `{2,3}`
start `S` with `|S| ≤ 3q − 1` never writes `2 Y'3Y' 3` at a position `g ≥ 2q`; the `2` may be a
start letter (`g < |S|`) or generated.

Evidence.  `scripts/gijswijt/second_sep_sat.py enum 4 13` enumerates every `{2,3}` start of length
`3q − 1` (a shorter start extends to one) for `q = 4..13`, up to 275 billion starts at `q = 13` (5.8 hours), runs each
orbit to death (none is alive at the 2000-step cap), and finds no `2Y'3Y'3` with `Y'` a root at
any `g ≥ 2q`.  The calibration `q = 3` has 3 hits, and `scripts/gijswijt/test_second_sep_sat.py` keeps the
controls (the scanner flags `tight_second_separator_counterexample` at `g = 44`).  Near misses
are rarer still: over the same starts, `2Y'3Y'` itself (any next letter) occurs at `g ≥ 2q`
only for `q = 5`, and there only as a death (`Y' = 2322`, then `2`, then `1`), never for
`q = 4` or `6 ≤ q ≤ 9`.  Where the word breaks (`scripts/gijswijt/second_sep_partial.py`,
`scripts/gijswijt/second_sep_breaks.py`, same starts): the longest written prefix stops inside the second
copy of `Y'`, never at the second separator except the `q = 5` death (longest prefixes 7, 10, 11,
12, 14, 16 of `2q + 1` for `q = 4..9`).  Most breaks are a `3` of `Y'` written as `2` (87% at
`q = 7`, 92% at `q = 9`): a deficient `3` of the second copy finds no supporting cube.  History is inert at the break: the
written letter equals the curling number of the bare word from the opening `2` (1,355,099 of
1,476,221 breaks at `q = 9`).  When the word does complete (long starts), each deficient `3` of
the second copy needs its own cube crossing the `2`; at `q = 5` two of them use periods 42 and 13,
a nested pair.  A naive Fine–Wilf collision does not force that nesting: two crossing cubes with
close periods (ratio 2, or a common factor, e.g. `(5,10)`, `(6,9)`, `(10,15)` at `q = 4`) coexist
as words (`scripts/gijswijt/second_sep_collide.py`, SAT, no orbit constraint).  Counting the blocks of consecutive `3`s
in the second copy that contain a deficient `3` (each block needs its own crossing support): most
roots need 2 or more, but some need only one at every `q` (2, 3, 5, 8, 11, 15, 21, 29, 42 roots for
`q = 4..12`).  For those single-block roots the question is only whether a short start can build
one cube of period `> q` crossing the `2`.  With arbitrary history (`scripts/gijswijt/single_block.py
threshold`, SAT, `g ≤ n + 40`): at `q = 4` the root `Y' = 223` first opens at start length 36,
`g = 44` (replayed), and its one support is the period 17 running from position 0 to 52, so the
start is two periods plus two letters, and the generation continues the period for 16 more
letters.  The root `Y' = 233` stays UNSAT for every start length up to 60.  Secondary SAT
evidence: `second_sep_sat.py q 0 0 caseB` (the `2` a start letter) is UNSAT for every root at
`q = 4..8`.  Only live roots matter (`shortStartSecondSeparatorFree_of_live`, in
`Gijswijt/LiveRoot.lean`): a root whose bare word over-curls at a generated offset is never
written.  The open case itself needs only one start per root, the event word `E = Y'3Y'3Y'`
(`ext_ext`; this is the form of `ThreeEventNoTwoReturn`, probed through `q = 18`).
`scripts/gijswijt/root_orbit.py 2 26` runs the orbit of `E` for every root up to `q = 26` (23.6 million roots
at `q = 26`): none writes `2Y'3Y'3` (the same `Y'`) at `g ≥ 2q`, none has a `2`-event of period
`p > 2q`, and all die before the 5000-step cap.  These orbits are short: at most 120 letters are
generated after `E` for every `q ≤ 26` (mean about 5 at `q = 26`), while a `2`-event of period
`p > 2q` needs `3q + 2` of them.  Every root orbit with at least 100 generated letters ends in
`funnelU` (`q = 12, 16, 20, 24`), so the long tails are the death funnel, a fixed word.  The
other root orbits end elsewhere, and their longest generated tails grow slowly (61, 63, 64, 73
at `q = 10, 14, 18, 22`), so at `q = 22` a tail of 73 already exceeds the 68 letters a `2`-event
would need: length alone does not settle any `q` here.  Nor does the event word shorten the
tail: against random `{2,3}` starts of the same length `3q − 1` and final curling number 2 (as
many as there are roots), the tails match (mean 4.9 for both at `q = 10..22`; maxima 116 and 117
at `q = 14`, 118 and 118 at `q = 22`; tails of at least `3q + 2` in about 1 in 30 of each at
`q = 14`, 1 in 730 against 1 in 890 at `q = 22`).  So a tail bound would have to be the general
one, which is the Curling Number Conjecture's own difficulty.  How far does the orbit of `E` get
into a return?  The longest match of `2E` at `g ≥ 2q` is `q + 1`, `q`, `q + 2`, `q + 7`, `q + 3`,
`q + 2`, …, `q + 2` for `q = 6..24` (never near the `2q + 1` letters of `2Y'3Y'3`; at most 11 roots
per `q` pass the first separator).  Random starts of the same length match `2S` about as far
(maxima `q + 1`, `q − 2`, `q`, `q + 1`, `q + 1` at `q = 8, 12, 16, 20, 22`), so the early break is
generic too, not a property of event words.  The arbitrary-history form is false (`tight_second_separator_counterexample`,
`late_second_separator_counterexample`), so a proof must use the short start. -/
def ShortStartSecondSeparatorFree : Prop :=
  ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ∀ Y : List ℕ, 3 ≤ Y.length →
    (∀ y ∈ Y, y = 2 ∨ y = 3) → curl (Y ++ 3 :: Y ++ 3 :: Y) ≤ 2 →
    S.length ≤ 3 * (Y.length + 1) - 1 →
    ∀ n g, 2 * (Y.length + 1) ≤ g → (∀ u ≤ n, curl (ext S u) ≠ 1) →
    g + 2 * Y.length + 3 ≤ (ext S n).length →
    ((ext S n).drop g).take (2 * Y.length + 3) ≠ 2 :: (Y ++ 3 :: Y ++ [3])

/-- A `3`-event of period `q` is `Y'3Y'3Y'` with `Y' = (ext S s).take (q − 1)`. -/
theorem threeEvent_eq_root {S : List ℕ} {s q : ℕ} (hw₃ : SeamEventWith S 3 s q 3) :
    ext S s = (ext S s).take (q - 1) ++ 3 :: (ext S s).take (q - 1) ++
      3 :: (ext S s).take (q - 1) := by
  obtain ⟨hq0, -, -, hW⟩ := hw₃
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [List.take_succ_cons] at hW
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.cons_append, List.cons.injEq, true_and] at hW
  simpa [List.append_assoc] using hW

/-- **Conjecture 22's open case for `q ≥ 4`, from `ShortStartSecondSeparatorFree`.**  With
`V = ext S s'` and `Y' = (ext S s).take (q − 1)`, the window of `V` at `g = p − 1 ≥ 2q` is
`2Y'3Y'3`, and `|S| ≤ |ext S s| = 3q − 1`. -/
theorem no_reduced_configuration_of_secondSeparator (h : ShortStartSecondSeparatorFree)
    {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3)
    {s q s' p : ℕ} (hss : s < s') (h₃ : AliveSeamEvent S 3 s) (hw₃ : SeamEventWith S 3 s q 3)
    (_hq : 2 * q ≤ S.length) (h₂ : AliveSeamEvent S 2 s') (hw₂ : SeamEventWith S 2 s' p 3)
    (hp : 2 * q < p) (hq4 : 4 ≤ q) : False := by
  obtain ⟨hp0, hV2, hcopy, -⟩ := reduced_second_copy_after_two hss hw₃ hw₂ hp
  obtain ⟨-, -, hV3⟩ := reduced_second_copy_threes hss hw₃ hw₂ hp
  have hcurl := curl_add_one_of_seamEventWith hw₃
  have hEY := threeEvent_eq_root hw₃
  have hlenE : (ext S s).length + 1 = 3 * q := hw₃.2.1
  have hlenV : (ext S s').length + 1 = 3 * p := hw₂.2.1
  have hSE : S.length ≤ (ext S s).length := by rw [length_ext]; omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (ext S s).take (q - 1) := ⟨_, rfl⟩
  rw [← hY] at hEY
  have hYlen : Y.length = q - 1 := by rw [hY, List.length_take]; omega
  have hYlet : ∀ y ∈ Y, y = 2 ∨ y = 3 := fun y hy =>
    alive_letters hS h₃.2 y (List.mem_of_mem_take (hY ▸ hy))
  have hroot : curl (Y ++ 3 :: Y ++ 3 :: Y) ≤ 2 := by rw [← hEY]; omega
  have hVlong : p - 1 + 2 * Y.length + 3 ≤ (ext S s').length := by omega
  -- the window of `V` at `p − 1`
  have hET : (ext S s).take (2 * q - 1) = Y ++ 3 :: Y := by
    rw [hEY]
    exact List.take_left' (by simp; omega)
  have hwin : ((ext S s').drop (p - 1)).take (2 * Y.length + 3) = 2 :: (Y ++ 3 :: Y ++ [3]) := by
    rw [← hET]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_cons, List.length_append,
        List.length_nil]
      omega
    intro i h1 h2
    rw [List.getElem_take, List.getElem_drop]
    have hi : i < 2 * q + 1 := by simp at h2; omega
    rcases i with _ | j
    · rw [List.getD_eq_getElem _ _ (by omega)] at hV2
      simpa using hV2
    · rw [List.getElem_cons_succ]
      by_cases hj : j < 2 * q - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        have := hcopy j hj
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
        convert this using 2
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        rw [List.getD_eq_getElem _ _ (by omega)] at hV3
        simp only [List.getElem_singleton]
        convert hV3 using 2
        omega
  exact h S hS Y (by omega) hYlet hroot (by omega) s' (p - 1) (by omega) h₂.2 hVlong hwin

/-- A 26-letter start used by `late_second_separator_counterexample`. -/
def start26 : List ℕ := [3,2,2,3,2,2,3,3,2,2,3,2,2,3,2,2,3,3,2,2,3,2,2,3,2,2]

/-- **Late counterexample: the start may not run through `2Y'`.**  The alive orbit of the
26-letter `start26` writes `2Y'3Y'3` with `Y' = 322` (a root: `curl (Y'3Y'3Y') = 2`, `q = 4`) at
position `22`.  The `2` and the first `Y'` are start letters; only `3Y'3` is generated.  So the
relaxation in which the start may run through `2Y'` and only `|S| ≤ p + q − 1` is assumed (here
`p = 23`, `|S| = 26 = p + q − 1`) is false at `q = 4`.  Found by `scripts/gijswijt/second_sep_sat.py 4 0
30 late` and checked by replaying the orbit. -/
theorem late_second_separator_counterexample :
    (∀ x ∈ start26, x = 2 ∨ x = 3) ∧ start26.length = 26 ∧
      (∀ u ≤ 5, curl (ext start26 u) ≠ 1) ∧
      curl ([3,2,2] ++ 3 :: [3,2,2] ++ 3 :: [3,2,2]) ≤ 2 ∧
      ((ext start26 5).drop 22).take (2 * [3,2,2].length + 3) =
        2 :: ([3,2,2] ++ 3 :: [3,2,2] ++ [3]) := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩ <;> native_decide

/-- A 44-letter start used by `tight_second_separator_counterexample`. -/
def start44 : List ℕ :=
  [3,2,2,2,2,3,2,2,2,3,2,2,2,3,3,2,2,3,2,2,2,2,3,2,2,2,3,2,2,2,3,3,2,2,3,2,2,2,2,3,2,2,2,3]

/-- **Tight counterexample: a generated `2` can open `2Y'3Y'3` after a long start.**  The alive
orbit of the 44-letter `start44` writes `2Y'3Y'3` with `Y' = 223` (a root, `q = 4`) at position
`44 = |S|`: every letter of the word is generated.  So forbidding the word with arbitrary history
(the `2` generated, `|S| ≤ g`) is false at `q = 4`, and `ShortStartSecondSeparatorFree` needs
`|S| ≤ 3q − 1`.  The start of a 67-letter word does the same at `g = 58` with `Y' = 322`.  Checked
by replaying the orbit.  How long must the start be?  At `q = 4` (SAT, `second_sep_sat.py 4 n
n+40`): starts of length 31 and 34 fail for `g ≤ n + 40` (so, by prefix monotonicity, no start
of length `≤ 34` succeeds with `34 ≤ g ≤ 74`), and 35 fails for `g ≤ 95`, while 36 succeeds
(`Y' = 223`, `g = 44`), against `3q − 1 = 11`.  The supporting cube there has period 17 and starts at
position 0, so the start holds about two periods of it.  At `q = 5` no start of length 40, 50, 60,
70, 100 or 101 succeeds for `g ≤ n + 60`, while 102 does (`Y' = 2322`, `g = 107`, replayed;
fixture `Q5_102`), so no start of length `≤ 101` succeeds with `101 ≤ g ≤ 161`.  There the final
`3` rests on a period-13 cube from 78, whose deficient `3` is repaired by a period-38 cube from
position 0, the same nesting as the 140-letter fixtures (periods 13 and 42 or 40); in both minimal
examples the outermost cube of the repair chain starts at position 0 (`scripts/gijswijt/cube_seed.py
support`): at `q = 4` period 17, opening with `3`, under-curls at its third-copy indices 0 and 1
(seed 36 = 2·17 + 2); at `q = 5` period 38, opening with `2`, so no defect at third-copy index 0,
but an under-curl at index 1 and an over-curl at index 2 (seed `≥ 79`, exact 102).  A defect near
the start of the outermost cube's third copy forces the seed past about twice its period; the
self-generating necklace control (`necklace21_short_seed_control`) shows such a defect is not
automatic; the saved 140-letter fixtures regenerate from their first 135 and 136 letters
(`scripts/gijswijt/test_cube_seed.py`).  An earlier version of this docstring also excluded 110 through
139: those runs were read through a filter that could never match the solver's output, so they
were never results.  In the fixtures the supporting cube has period 13 (`< 3q`), and `2Y'3Y'` occurs in the history at
30, 43 | 72, 85 | 114, 127, 140: pairs at spacing 13, repeating at about 42, so the start carries a
two-level power hierarchy rather than just a long seed.  In every such example the support period `u`
is nearly self-generating: the bare `u u u[:i]` has curling number `u[i]` except at one or two
indices (`0, 1` for the 36-letter start, where those letters are still start letters; one index
at `q = 5`, where history raises the curl).  Since history only raises curls, a short start can
absorb neither kind of failure, which is where a proof might grip.  At `q = 6` no start of length 100 succeeds
for `g ≤ 160`.  Within these position windows the
history needed far exceeds the `3q − 1` the conjecture allows; the successes are upper bounds on
the unrestricted minimum, the failures hold only for the stated windows, and three values of `q`
do not establish a growth rate. -/
theorem tight_second_separator_counterexample :
    (∀ x ∈ start44, x = 2 ∨ x = 3) ∧ start44.length = 44 ∧
      (∀ u ≤ 9, curl (ext start44 u) ≠ 1) ∧
      curl ([2,2,3] ++ 3 :: [2,2,3] ++ 3 :: [2,2,3]) ≤ 2 ∧
      ((ext start44 9).drop 44).take (2 * [2,2,3].length + 3) =
        2 :: ([2,2,3] ++ 3 :: [2,2,3] ++ [3]) := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩ <;> native_decide

/-- **Generic orbits do return to their own start.**  The 11-letter start `22322232232` (length
`3q − 1` for `q = 4`, final curling number 2, no `3`-event structure) has an alive `2`-event of
period `21 > 2q`: `2 :: V[:62]` is a cube.  So "no orbit returns to `2·S` at a period above
`2q`" is false for general short starts, and a proof of Conjecture 22's open case must use the
event word `E = Y'3Y'3Y'` (or its root property), not just the shape of a short start.  Random
starts (a one-off probe, 2 million per length, about 860 thousand with final curl 2): 2-events of
period `> 2q` in 6885, 1363, 170, 35, 0, 0 of them at lengths 11, 14, 17, 20, 26, 32; the
event-word orbits have none at any `q ≤ 26` (`scripts/gijswijt/root_orbit.py`).  At these rates the
random returns are already too rare by length 26 to be seen among the root counts, so the
zero for event words does not by itself show that they are special. -/
theorem generic_start_self_return :
    curl [2,2,3,2,2,2,3,2,2,3,2] = 2 ∧
      (∀ u ≤ 51, curl (ext [2,2,3,2,2,2,3,2,2,3,2] u) ≠ 1) ∧
      SeamEventWith [2,2,3,2,2,2,3,2,2,3,2] 2 51 21 3 := by
  refine ⟨?_, ?_, ?_⟩
  · native_decide
  · native_decide
  · unfold SeamEventWith; native_decide

/-! ### Far cube period against start length

The per-start form of bounded cubes, "far cube period `≤ C · |S|`", would prove CNC for `{2,3}`
starts through `immortal_long_cubes`.  The best ladder seeds give `p / n ≈ 3.17` (621/197,
18441/5816).  SAT (`scripts/gijswijt/short_start_sat.py`, CaDiCaL, any start shape, calibrated: period 21
needs 8 letters, period 13 needs 18) finds no start of length 20–40 reaching a period-114 cube. -/

/-- Checked by SAT (`scripts/gijswijt/short_start_sat.py 114 n n 30` for each `n` in 20–40): no `{2,3}`
start of length 20–40 whose orbit writes only `2`s and `3`s ends, at length 342–372, in a cube of
period 114.  The window on the length is the encoding's limit.  The same check is also UNSAT at
the isolated lengths 42, 46, 50, 55, 60, 70, 80, 90, 100 and 110 (not covered by this statement); the
known 116-letter seed (`cubeSeed_counter114`) bounds the threshold above.  For period 90 the
sequential sweep is UNSAT for every length up to 67 (window 270–300). -/
theorem no_short_start_cube114 : ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) →
    20 ≤ S.length → S.length ≤ 40 → ∀ n, 342 ≤ (ext S n).length → (ext S n).length ≤ 372 →
    (∀ u < n, 2 ≤ curl (ext S u) ∧ curl (ext S u) ≤ 3) → ¬ EndsInCube (ext S n) 114 := by
  sorry

end LeanFormalizations.Gijswijt
