/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CNC

/-!
# Descent: dropping letters from the start of an immortal orbit

`curl l.tail ≤ curl l` always (suffix lemma); it is strict only when `l` *is* a `curl l`-th power
(every maximal witness covers the whole word).  Consequences for a hypothetical immortal orbit:

* `immortal_tail_or_event`: drop the first start letter, or meet a perfect-power prefix event.
* `exists_minimal_immortal_event`: a shortest immortal start has such an event.
* `immortal_shift_dichotomy`: either every shift of the orbit is again an immortal orbit, or a fixed
  shift has infinitely many prefixes that are exact `k`-th powers, `k ≥ 2`.

Data (`scripts/gijswijt/events.py`): every Chaffin–Sloane record start (lengths 2–48) has an event, and the
event shows the start is periodic with a long period that the tail completes: the length-48
record is a prefix of `Y³` with `|Y| = 20`, completed at step 60.
-/

namespace LeanFormalizations.Gijswijt

/-- `l` is exactly its own curling power: `l = Y ^ curl l`. -/
def PowerEvent (l : List ℕ) : Prop :=
  ∃ Y : List ℕ, Y ≠ [] ∧ l = (List.replicate (curl l) Y).flatten

/-- Dropping the first letter lowers the curling number only at a power event. -/
theorem powerEvent_of_curl_tail_lt {l : List ℕ} (h : curl l.tail < curl l) : PowerEvent l := by
  have hl : l ≠ [] := by rintro rfl; simp at h
  obtain ⟨X, Y, hY, hXY⟩ := (curl_isGreatest hl).1
  refine ⟨Y, hY, ?_⟩
  cases X with
  | nil => simpa using hXY
  | cons a X =>
    exfalso
    have hE : EndsInPower l.tail (curl l) := ⟨X, Y, hY, by
      conv_lhs => rw [hXY]
      rfl⟩
    have := curl_ge hE
    omega

/-- Drop a start letter, or meet a power event. -/
theorem immortal_tail_or_event {S : List ℕ} (h : Immortal S) :
    Immortal S.tail ∨ ∃ n, PowerEvent (ext S n) := by
  by_contra hc
  rw [not_or, not_exists] at hc
  obtain ⟨hnt, hne⟩ := hc
  have hS : S ≠ [] := by rintro rfl; exact h 0 (by decide)
  have hext : ∀ n, ext S n ≠ [] := by
    intro n hn
    have := length_ext S n
    rw [hn] at this
    exact hS (List.length_eq_zero_iff.1 (by simp at this; omega))
  have hcurl : ∀ n, curl (ext S n).tail = curl (ext S n) := by
    intro n
    apply le_antisymm
    · rcases eq_or_ne (ext S n).tail [] with ht | ht
      · rw [ht]; exact one_le_curl _
      · exact curl_le_of_suffix (List.tail_suffix _) ht
    · by_contra hlt
      exact hne n (powerEvent_of_curl_tail_lt (by omega))
  have key : ∀ n, ext S.tail n = (ext S n).tail := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [ext]
      rw [ih, hcurl, List.tail_append_of_ne_nil (hext n)]
  apply hnt
  intro n
  rw [key, hcurl]
  exact h n

/-- If any immortal start exists, a shortest one has a power event. -/
theorem exists_minimal_immortal_event (h : ∃ S, Immortal S) :
    ∃ S, Immortal S ∧ (∀ S', Immortal S' → S.length ≤ S'.length) ∧ ∃ n, PowerEvent (ext S n) := by
  classical
  have hex : ∃ n, ∃ S, Immortal S ∧ S.length = n := by
    obtain ⟨S, hS⟩ := h
    exact ⟨_, S, hS, rfl⟩
  obtain ⟨S, hS, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ S', Immortal S' → S.length ≤ S'.length := fun S' hS' =>
    hlen ▸ Nat.find_min' hex ⟨S', hS', rfl⟩
  refine ⟨S, hS, hmin, ?_⟩
  rcases immortal_tail_or_event hS with ht | hev
  · exfalso
    have h1 := hmin _ ht
    have hS0 : S ≠ [] := by rintro rfl; exact hS 0 (by decide)
    have h2 : S.tail.length < S.length := by
      cases S with
      | nil => exact absurd rfl hS0
      | cons a S => simp
    omega
  · exact hev

/-- The shift of an infinite word. -/
def shift (w : ℕ → ℕ) (j : ℕ) : ℕ → ℕ := fun i => w (i + j)

theorem pre_succ (w : ℕ → ℕ) (n : ℕ) : pre w (n + 1) = pre w n ++ [w n] := by
  simp [pre, List.range_succ]

theorem length_pre (w : ℕ → ℕ) (n : ℕ) : (pre w n).length = n := by simp [pre]

theorem orbit_curl_pre (S : List ℕ) {m : ℕ} (hm : S.length ≤ m) :
    orbit S m = curl (pre (orbit S) m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [orbit_length_add, pre_orbit]

theorem immortal_curl_pre {S : List ℕ} (h : Immortal S) {m : ℕ} (hm : S.length ≤ m) :
    curl (pre (orbit S) m) ≠ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pre_orbit]
  exact h n

/-- If dropping `j` letters eventually never changes the curling number, the `j`-shift of the
orbit is the orbit of an immortal start. -/
theorem immortal_shift_of_eventually {S : List ℕ} (h : Immortal S) {j M : ℕ} (hjM : j ≤ M)
    (hSM : S.length ≤ M)
    (hM : ∀ m ≥ M, curl ((pre (orbit S) m).drop j) = curl (pre (orbit S) m)) :
    ∃ S', Immortal S' ∧ orbit S' = shift (orbit S) j := by
  have key : ∀ n, ext ((pre (orbit S) M).drop j) n = (pre (orbit S) (M + n)).drop j := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ext, ih, hM _ (by omega), ← add_assoc, pre_succ,
        List.drop_append_of_le_length (by rw [length_pre]; omega),
        ← orbit_curl_pre S (m := M + n) (by omega)]
  refine ⟨(pre (orbit S) M).drop j, fun n => ?_, ?_⟩
  · rw [key, hM _ (by omega)]
    exact immortal_curl_pre h (by omega)
  · funext i
    show (ext _ (i + 1)).getD i 0 = orbit S (i + j)
    rw [key, List.getD_eq_getElem?_getD, List.getElem?_drop,
      getElem?_pre (show j + i < M + (i + 1) by omega), Option.getD_some, add_comm]

/-- **Shift dichotomy.**  Either every shift of an immortal orbit is the orbit of some immortal
start, or some fixed shift has infinitely many prefixes that are exact `k`-th powers (`k ≥ 2`).
English proof: if shift `j` fails, infinitely many steps `m` have all maximal witnesses starting
before `j`; pigeonhole on the start `d < j`. -/
theorem immortal_shift_dichotomy {S : List ℕ} (h : Immortal S) :
    (∀ j, ∃ S', Immortal S' ∧ orbit S' = shift (orbit S) j) ∨
    ∃ d, Set.Infinite {m | ∃ Y : List ℕ, Y ≠ [] ∧ ∃ k ≥ 2,
      (pre (orbit S) m).drop d = (List.replicate k Y).flatten} := by
  classical
  by_cases hall : ∀ j, ∃ M, ∀ m ≥ M,
      curl ((pre (orbit S) m).drop j) = curl (pre (orbit S) m)
  · left
    intro j
    obtain ⟨M, hM⟩ := hall j
    exact immortal_shift_of_eventually h (M := M + j + S.length) (by omega) (by omega)
      (fun m hm => hM m (by omega))
  · right
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    by_contra hfin
    push Not at hfin
    have hU := Set.Finite.biUnion (Set.finite_Iio j) (fun d _ => hfin d)
    obtain ⟨B, hB⟩ := hU.bddAbove
    obtain ⟨m, hm, hne⟩ := hj (B + j + S.length + 1)
    have hlen := length_pre (orbit S) m
    have hpne : pre (orbit S) m ≠ [] := by
      intro he; rw [he] at hlen; simp at hlen; omega
    obtain ⟨X, Y, hY, hXY⟩ := (curl_isGreatest hpne).1
    have hk2 : 2 ≤ curl (pre (orbit S) m) := by
      have := immortal_curl_pre h (m := m) (by omega)
      have := one_le_curl (pre (orbit S) m)
      omega
    rcases Nat.lt_or_ge X.length j with hX | hX
    · have hmem : m ∈ ⋃ d ∈ Set.Iio j, {m | ∃ Y : List ℕ, Y ≠ [] ∧ ∃ k ≥ 2,
          (pre (orbit S) m).drop d = (List.replicate k Y).flatten} := by
        refine Set.mem_iUnion₂.2 ⟨X.length, hX, Y, hY, _, hk2, ?_⟩
        conv_lhs => rw [hXY]
        exact List.drop_left
      have := hB hmem
      omega
    · apply hne
      apply le_antisymm
      · apply curl_le_of_suffix (List.drop_suffix _ _)
        intro hd
        have := congrArg List.length hd
        simp at this
        omega
      · apply curl_ge
        refine ⟨X.drop j, Y, hY, ?_⟩
        conv_lhs => rw [hXY]
        exact List.drop_append_of_le_length hX

/-- Record starts have power events (Chaffin–Sloane's length-48 record: `Y³`, `|Y| = 20`, at
step 12 of its orbit, i.e. prefix length 60). -/
theorem record48_event :
    PowerEvent (ext [2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3] 12) := by
  refine ⟨(ext [2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3,2,2,2,3,2,2,2,3,2,2,3,2,2,2,3,2,2,3,2,3] 12).take 20,
    by native_decide, by native_decide⟩

/-! ## Power starts

`exists_minimal_immortal_event` puts an exact curling power `Y ^ curl` on any immortal orbit, and
that prefix is itself an immortal start.  So the conjecture only needs checking on power starts. -/

/-- **Power starts suffice.**  CNC holds iff no exact curling power `Y ^ curl` is immortal. -/
theorem ext_ext (S : List ℕ) (n m : ℕ) : ext (ext S n) m = ext S (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, ext, ext, ih]

theorem Immortal.ext {S : List ℕ} (h : Immortal S) (n : ℕ) : Immortal (ext S n) := by
  intro m
  rw [ext_ext]
  exact h (n + m)

theorem cnc_iff_powerEvent_starts :
    CurlingNumberConjecture ↔ ∀ S, PowerEvent S → ¬ Immortal S := by
  rw [curlingNumberConjecture_iff]
  refine ⟨fun h S _ => h S, fun h S hS => ?_⟩
  obtain ⟨S', hS', -, n, hev⟩ := exists_minimal_immortal_event ⟨S, hS⟩
  exact h _ hev (hS'.ext n)

/-- Runs the orbit for at most `f` steps; `true` once some curling number is `1`. -/
def deathWithin : ℕ → List ℕ → Bool
  | 0, _ => false
  | f + 1, S => curl S == 1 || deathWithin f (S ++ [curl S])

theorem deathWithin_spec {f : ℕ} {S : List ℕ} (h : deathWithin f S = true) :
    ∃ n < f, curl (ext S n) = 1 := by
  induction f generalizing S with
  | zero => simp [deathWithin] at h
  | succ f ih =>
    simp only [deathWithin, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, h⟩
    · obtain ⟨n, hn, hc⟩ := ih h
      refine ⟨n + 1, by omega, ?_⟩
      have e : S ++ [curl S] = ext S 1 := rfl
      rw [e, ext_ext, add_comm] at hc
      exact hc

/-- Believed (`scripts/gijswijt/powerstart.py`): every power start `Y ^ k` with `Y` over
`{2, 3}`, `|Y| ≤ 27`, `k ∈ {2, 3}` dies within 123 steps.  The longest tail is 121 (`k = 3`,
`|Y| ≥ 21`, flat through 27; start lengths up to 81); `k = 2` plateaus at 120 from `|Y| = 14`.  Known-answer control: the 48-record's event
`Y³`, `|Y| = 20`, has tail 119 (= 131 − 12), matching the `k = 3, |Y| = 20` row.  The plateau
matches Chaffin–Sloane's 120 for start lengths 22–47.  Power starts are not sparse, though:
roughly `0.7 · 2^m` of the `2^m` blocks give a power event for `k = 2`. -/
theorem powerStarts_mortal :
    ∀ m ≤ 27, ∀ c < 2 ^ m, ∀ k ∈ [2, 3],
      deathWithin 123 (List.replicate k ((bits m c).map (· + 2))).flatten = true := by
  sorry

end LeanFormalizations.Gijswijt
