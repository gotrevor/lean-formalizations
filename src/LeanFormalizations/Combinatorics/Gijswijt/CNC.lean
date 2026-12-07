/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Curling

/-!
# The Curling Number Conjecture: structure of an immortal orbit

Start from a finite list `S` and repeatedly append its curling number.  The Curling Number
Conjecture (Chaffin–Linderman–Sloane–Wilks, arXiv:1212.6102; formal-conjectures
`Arxiv.«0912.2382».curling_number_conjecture`, stated over `ℤ`) says a `1` is eventually appended.
We state it over `ℕ` (a special case of the `ℤ` form).  An orbit that never reaches `1` is
*immortal*; the conjecture says there are none.

What this file records (2026-10-06):

* `curl_map_of_injective`, `extCode_map`: the curling number ignores letter names, so CNC is a
  statement about the *exponent machine*: append an injective code of the current exponent.
  Relabelled systems (e.g. swap 2 ↔ 3) are conjugate, never independent siblings.
* `curl_append_fresh`, `immortal_mem_start`: an immortal orbit only ever appends letters of its
  start (folklore; Chaffin–Sloane note the boundedness).
* `immortal_not_eventuallyPeriodic` and `immortal_long_witnesses` (Lemma A): an immortal orbit is
  aperiodic, and for every `P` the curling number is decided infinitely often by a witness of
  period `> P` only.  A finite-memory mechanism cannot keep an orbit alive.
* `immortal_tight_squares`: from Mignosi–Restivo–Salemi, an immortal orbit infinitely often
  appends a `2` whose prefix has *no* suffix repetition of exponent `≥ φ²`.
* `relaxation_sibling` (a closed route, see `Maze.lean`): "every long prefix ends in a square and
  in no fourth power" is satisfied by the Fibonacci word, so no argument using only those two
  properties can prove CNC over `{2,3}`.
-/

namespace LeanFormalizations.Gijswijt

open Real

/-! ## The orbit -/

/-- `ext S n`: the start `S` followed by `n` curling steps. -/
def ext (S : List ℕ) : ℕ → List ℕ
  | 0 => S
  | n + 1 => ext S n ++ [curl (ext S n)]

/-- The Curling Number Conjecture over `ℕ`. -/
def CurlingNumberConjecture : Prop :=
  ∀ S : List ℕ, S ≠ [] → ∃ n, curl (ext S n) = 1

/-- An orbit that never reaches `1`. -/
def Immortal (S : List ℕ) : Prop := ∀ n, curl (ext S n) ≠ 1

theorem curlingNumberConjecture_iff :
    CurlingNumberConjecture ↔ ∀ S : List ℕ, ¬ Immortal S := by
  unfold CurlingNumberConjecture Immortal
  constructor
  · intro h S hS
    rcases eq_or_ne S [] with rfl | hne
    · exact hS 0 (by decide)
    · obtain ⟨n, hn⟩ := h S hne
      exact hS n hn
  · intro h S _
    simpa using h S

/-- The orbit as an infinite word (`orbit S i` is the `i`-th letter, 0-indexed). -/
def orbit (S : List ℕ) (i : ℕ) : ℕ := (ext S (i + 1)).getD i 0

/-- The first `n` letters of an infinite word. -/
def pre (w : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map w

theorem length_ext (S : List ℕ) (n : ℕ) : (ext S n).length = S.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ext, ih]; omega

theorem ext_prefix (S : List ℕ) {n m : ℕ} (h : n ≤ m) : ext S n <+: ext S m := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact List.prefix_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact (ih (by omega)).trans (List.prefix_append _ _)
    · obtain rfl : n = m + 1 := by omega
      exact List.prefix_refl _

theorem orbit_eq_getElem (S : List ℕ) {n i : ℕ} (hi : i < S.length + n) :
    orbit S i = (ext S n)[i]'(by rw [length_ext]; exact hi) := by
  unfold orbit
  have h1 : i < (ext S (i + 1)).length := by rw [length_ext]; omega
  rw [List.getD_eq_getElem _ _ h1]
  rcases le_total (i + 1) n with h | h
  · exact ((ext_prefix S h).getElem h1)
  · exact ((ext_prefix S h).getElem _).symm

theorem pre_orbit (S : List ℕ) (n : ℕ) : pre (orbit S) (S.length + n) = ext S n := by
  apply List.ext_getElem
  · simp [pre, length_ext]
  · intro i h1 h2
    simp only [pre, List.getElem_map, List.getElem_range]
    exact orbit_eq_getElem S (by simpa [pre] using h1)

/-! ## Letter names do not matter -/

theorem map_prefix_map_iff {f : ℕ → ℕ} (hf : Function.Injective f) {a b : List ℕ} :
    a.map f <+: b.map f ↔ a <+: b := by
  constructor
  · intro h
    rw [List.prefix_iff_eq_take] at h ⊢
    rw [List.length_map, ← List.map_take] at h
    exact List.map_injective_iff.2 hf h
  · exact fun h => h.map f

theorem reps_map {f : ℕ → ℕ} (hf : Function.Injective f) (y r : List ℕ) :
    reps (y.map f) (r.map f) = reps y r := by
  rcases eq_or_ne y [] with rfl | hy
  · simp [reps_eq]
  have hy' : y.map f ≠ [] := by simpa using hy
  apply eq_of_forall_le_iff
  intro k
  rw [le_reps_iff hy', le_reps_iff hy, ← List.map_replicate (f := List.map f), ← List.map_flatten,
    map_prefix_map_iff hf]

/-- The curling number is invariant under injective relabelling. -/
theorem curl_map_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) (l : List ℕ) :
    curl (l.map f) = curl l := by
  simp only [curl, ← List.map_reverse, List.length_map, ← List.map_take, reps_map hf]

/-- The exponent machine with code `f`: append `f (curl ·)`. -/
def extCode (f : ℕ → ℕ) (S : List ℕ) : ℕ → List ℕ
  | 0 => S
  | n + 1 => extCode f S n ++ [f (curl (extCode f S n))]

/-- Relabelling conjugates the plain orbit to the coded one. -/
theorem extCode_map {f : ℕ → ℕ} (hf : Function.Injective f) (S : List ℕ) (n : ℕ) :
    extCode f (S.map f) n = (ext S n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [extCode, ext, ih, curl_map_of_injective hf]

/-! ## Fresh letters and boundedness -/

/-- A letter not seen before cannot end a square. -/
theorem curl_append_fresh {l : List ℕ} {v : ℕ} (hv : v ∉ l) : curl (l ++ [v]) = 1 := by
  have hne : l ++ [v] ≠ [] := by simp
  obtain ⟨X, Y, hY, hXY⟩ := (curl_isGreatest hne).1
  by_contra hc
  have h2 : 2 ≤ curl (l ++ [v]) := by have := one_le_curl (l ++ [v]); omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
  rw [hk, add_comm, List.replicate_add, List.flatten_append] at hXY
  obtain ⟨Y₀, a, rfl⟩ : ∃ Y₀ a, Y = Y₀ ++ [a] :=
    ⟨Y.dropLast, Y.getLast hY, (List.dropLast_append_getLast hY).symm⟩
  have := congrArg List.reverse hXY
  simp at this
  obtain ⟨rfl, h⟩ := this
  apply hv
  rw [← List.mem_reverse, h]
  simp

theorem orbit_length_add (S : List ℕ) (n : ℕ) : orbit S (S.length + n) = curl (ext S n) := by
  rw [orbit_eq_getElem S (n := n + 1) (by omega)]
  simp [ext, List.getElem_append_right, length_ext]

theorem ext_mem_start {S : List ℕ} (h : Immortal S) (n : ℕ) :
    curl (ext S n) ∈ S ∧ ∀ x ∈ ext S n, x ∈ S := by
  induction n with
  | zero =>
    refine ⟨?_, fun x hx => hx⟩
    by_contra hc
    exact h 1 (curl_append_fresh hc)
  | succ n ih =>
    have hall : ∀ x ∈ ext S (n + 1), x ∈ S := by
      intro x hx
      simp only [ext, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih.2 x hx
      · exact ih.1
    refine ⟨?_, hall⟩
    by_contra hc
    exact h (n + 2) (curl_append_fresh fun hm => hc (hall _ hm))

/-- An immortal orbit only appends letters of its start. -/
theorem immortal_mem_start {S : List ℕ} (h : Immortal S) (n : ℕ) : curl (ext S n) ∈ S := by
  exact (ext_mem_start h n).1

theorem orbit_mem_start {S : List ℕ} (h : Immortal S) (i : ℕ) : orbit S i ∈ S := by
  rw [orbit_eq_getElem S (n := i + 1) (by omega)]
  exact (ext_mem_start h _).2 _ (List.getElem_mem _)

/-! ## Lemma A: immortal orbits need unboundedly long witnesses -/

/-- `w` is eventually periodic. -/
def EventuallyPeriodic (w : ℕ → ℕ) : Prop := ∃ p N, 0 < p ∧ ∀ i ≥ N, w (i + p) = w i

theorem pre_add (w : ℕ → ℕ) (a b : ℕ) :
    pre w (a + b) = pre w a ++ (List.range b).map (fun t => w (a + t)) := by
  simp [pre, List.range_add, Function.comp_def]

theorem endsInPower_mono {l : List ℕ} {k c : ℕ} (h : EndsInPower l c) (hk : k ≤ c) :
    EndsInPower l k := by
  obtain ⟨X, Y, hY, rfl⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨X ++ (List.replicate d Y).flatten, Y, hY, ?_⟩
  rw [add_comm, List.replicate_add, List.flatten_append, List.append_assoc]

theorem periodic_pre {w : ℕ → ℕ} {p N : ℕ} (hw : ∀ i ≥ N, w (i + p) = w i) (j : ℕ) :
    pre w (N + j * p) =
      pre w N ++ (List.replicate j ((List.range p).map fun t => w (N + t))).flatten := by
  have key : ∀ j t, w (N + j * p + t) = w (N + t) := by
    intro j t
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show N + (j + 1) * p + t = (N + j * p + t) + p by ring, hw _ (by omega), ih]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show N + (j + 1) * p = N + j * p + p by ring, pre_add, ih, List.replicate_succ',
      List.flatten_append, List.flatten_singleton, List.append_assoc]
    congr 2
    congr 1
    funext t
    exact key j t

/-- An immortal orbit is not eventually periodic: periodicity forces unbounded curling numbers,
while `immortal_mem_start` bounds them. -/
theorem immortal_not_eventuallyPeriodic {S : List ℕ} (h : Immortal S) :
    ¬ EventuallyPeriodic (orbit S) := by
  rintro ⟨p, N, hp, hw⟩
  have hw' : ∀ i ≥ N + S.length, orbit S (i + p) = orbit S i := fun i hi => hw i (by omega)
  have hpow := periodic_pre hw' (S.sum + 1)
  have hE : EndsInPower (pre (orbit S) (N + S.length + (S.sum + 1) * p)) (S.sum + 1) :=
    ⟨_, _, by simp [List.range_eq_nil]; omega, hpow⟩
  have hle := curl_ge hE
  rw [show N + S.length + (S.sum + 1) * p = S.length + (N + (S.sum + 1) * p) by ring,
    pre_orbit] at hle
  have := List.le_sum_of_mem (immortal_mem_start h (N + (S.sum + 1) * p))
  omega

/-- The curling number computed from periods `≤ P` only. -/
def localCurl (P : ℕ) (l : List ℕ) : ℕ :=
  let r := l.reverse
  ((List.range (min P r.length)).map fun i => reps (r.take (i + 1)) r).foldl max 1

theorem localCurl_le_curl (P : ℕ) (l : List ℕ) : localCurl P l ≤ curl l := by
  unfold localCurl
  rcases foldl_max_eq_or_mem
      ((List.range (min P l.reverse.length)).map fun i => reps (l.reverse.take (i + 1)) l.reverse) 1
    with h | h
  · simp only at h ⊢
    rw [h]; exact one_le_curl l
  · simp only at h ⊢
    obtain ⟨i, hi, hmem⟩ := List.mem_map.1 h
    unfold curl
    refine le_trans (le_of_eq ?_) (mem_le_foldl_max (List.mem_map.2 ⟨i, ?_, hmem⟩) 1)
    · rfl
    · simp only [List.mem_range] at hi ⊢; omega

theorem reps_take {y r : List ℕ} {P B K : ℕ} (hy : y.length ≤ P) (hr : reps y r ≤ B)
    (hK : B * P ≤ K) : reps y (r.take K) = reps y r := by
  rcases eq_or_ne y [] with rfl | hy0
  · simp [reps_eq]
  apply eq_of_forall_le_iff
  intro k
  rw [le_reps_iff hy0, le_reps_iff hy0, List.prefix_take_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have hk : k ≤ B := ((le_reps_iff hy0 k r).2 h).trans hr
    simp
    nlinarith

theorem localCurl_trunc {P B : ℕ} {l : List ℕ} (hl : localCurl P l ≤ B) :
    localCurl P (l.reverse.take (B * P + P)).reverse = localCurl P l := by
  unfold localCurl at hl ⊢
  simp only [List.reverse_reverse, List.length_take] at hl ⊢
  have hmin : min P (min (B * P + P) l.reverse.length) = min P l.reverse.length := by omega
  rw [hmin]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [List.take_take, show min (i + 1) (B * P + P) = i + 1 by omega]
  apply reps_take (P := P) (B := B)
  · simp; omega
  · exact (mem_le_foldl_max (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) 1).trans hl
  · omega

theorem take_cons_take (c : ℕ) (l : List ℕ) (K : ℕ) :
    (c :: l).take K = (c :: l.take K).take K := by
  cases K with
  | zero => simp
  | succ k => simp [List.take_take]

theorem finite_bounded_lists (K B : ℕ) :
    {u : List ℕ | u.length ≤ K ∧ ∀ x ∈ u, x ≤ B}.Finite := by
  refine ((List.finite_length_le (Fin (B + 1)) K).image (List.map Fin.val)).subset ?_
  rintro u ⟨hu, hb⟩
  refine ⟨u.pmap (fun x hx => (⟨x, Nat.lt_succ_of_le hx⟩ : Fin (B + 1))) hb, by simpa using hu, ?_⟩
  simp [List.map_pmap]

/-- **Lemma A.**  For every `P`, infinitely many steps of an immortal orbit are decided only by a
witness of period `> P`.  English proof: otherwise from some step on the next letter is
`localCurl P` of the last `(B+1)·P` letters (`B` = max of the start, by `immortal_mem_start`), a
finite-state rule, so the orbit is eventually periodic, contradicting
`immortal_not_eventuallyPeriodic`. -/
theorem immortal_long_witnesses {S : List ℕ} (h : Immortal S) (P N : ℕ) :
    ∃ n ≥ N, localCurl P (ext S n) < curl (ext S n) := by
  by_contra hcon
  push Not at hcon
  have hB : ∀ n, curl (ext S n) ≤ S.sum := fun n => List.le_sum_of_mem (immortal_mem_start h n)
  let G : List ℕ → ℕ := fun u => localCurl P u.reverse
  let st : ℕ → List ℕ := fun n => (ext S n).reverse.take (S.sum * P + P)
  have hG : ∀ n ≥ N, curl (ext S n) = G (st n) := by
    intro n hn
    have e : localCurl P (ext S n) = curl (ext S n) :=
      le_antisymm (localCurl_le_curl _ _) (hcon n hn)
    simp only [G, st]
    rw [localCurl_trunc (B := S.sum) (by rw [e]; exact hB n), e]
  have hst : ∀ n ≥ N, st (n + 1) = (G (st n) :: st n).take (S.sum * P + P) := by
    intro n hn
    rw [← hG n hn]
    simp only [st, ext, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact take_cons_take _ _ _
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun m => st (N + m)) (t := {u | u.length ≤ S.sum * P + P ∧ ∀ x ∈ u, x ≤ S.sum})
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

/-! ## Mignosi–Restivo–Salemi and tight squares -/

/-- `w 0 ⋯ w (n-1)` ends in a factor of length `a` with period `b`. -/
def SuffixRep (w : ℕ → ℕ) (n a b : ℕ) : Prop :=
  0 < b ∧ b ≤ a ∧ a ≤ n ∧ ∀ i, n - a ≤ i → i + b < n → w i = w (i + b)

/-- Mignosi, Restivo, Salemi, *Periodicity and the golden ratio*, TCS 204 (1998): over a finite
alphabet, if all sufficiently long prefixes end in a repetition of exponent `≥ φ²`, the word is
eventually periodic.  (Bounded `ℕ`-valued words are words over a finite alphabet.) -/
def Literature.MignosiRestivoSalemi : Prop :=
  ∀ w : ℕ → ℕ, (∃ B, ∀ i, w i ≤ B) →
    (∃ N, ∀ n ≥ N, ∃ a b, SuffixRep w n a b ∧ goldenRatio ^ 2 * b ≤ a) →
    EventuallyPeriodic w

theorem getElem?_pre {w : ℕ → ℕ} {m i : ℕ} (h : i < m) : (pre w m)[i]? = some (w i) := by
  simp [pre, h]

theorem suffixRep_of_power {w : ℕ → ℕ} {m k : ℕ} {X Y : List ℕ} (hY : Y ≠ []) (hk : 1 ≤ k)
    (h : pre w m = X ++ (List.replicate k Y).flatten) :
    SuffixRep w m (k * Y.length) Y.length := by
  have hlen := congrArg List.length h
  simp [pre] at hlen
  have hb := List.length_pos_of_ne_nil hY
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨hb, by nlinarith, by omega, ?_⟩
  intro i hi1 hi2
  have hmul : (k' + 1) * Y.length = k' * Y.length + Y.length := by ring
  rw [hmul] at hlen hi1
  have hZ : (List.replicate k' Y).flatten.length = k' * Y.length := by simp
  have e1 : pre w m = (X ++ Y) ++ (List.replicate k' Y).flatten := by
    rw [h, List.replicate_succ, List.flatten_cons, List.append_assoc]
  have e2 : pre w m = X ++ ((List.replicate k' Y).flatten ++ Y) := by
    rw [h, List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have a1 := getElem?_pre (w := w) (show i < m by omega)
  have a2 := getElem?_pre (w := w) (show i + Y.length < m by omega)
  rw [e2, List.getElem?_append_right (by omega), List.getElem?_append_left (by
    rw [hZ]; omega)] at a1
  rw [e1, List.getElem?_append_right (by simp; omega)] at a2
  simp only [List.length_append] at a2
  rw [show i + Y.length - (X.length + Y.length) = i - X.length by omega, a1] at a2
  exact Option.some_injective _ a2

/-- An immortal orbit appends, infinitely often, a `2` after a prefix with no suffix repetition
of exponent `≥ φ² ≈ 2.618`. -/
theorem immortal_tight_squares (hMRS : Literature.MignosiRestivoSalemi) {S : List ℕ}
    (h : Immortal S) (N : ℕ) :
    ∃ n ≥ N, curl (ext S n) = 2 ∧
      ∀ a b, SuffixRep (orbit S) (S.length + n) a b → (a : ℝ) < goldenRatio ^ 2 * b := by
  by_contra hcon
  push Not at hcon
  apply immortal_not_eventuallyPeriodic h
  apply hMRS
  · exact ⟨S.sum, fun i => List.le_sum_of_mem (orbit_mem_start h i)⟩
  · refine ⟨S.length + N, fun m hm => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = S.length + n := ⟨m - S.length, by omega⟩
    have hc1 := h n
    have hc0 := one_le_curl (ext S n)
    by_cases h2 : curl (ext S n) = 2
    · exact hcon n (by omega) h2
    · have hne : ext S n ≠ [] := by
        intro he; apply hc1; rw [he]; rfl
      obtain ⟨X, Y, hY, hXY⟩ :=
        endsInPower_mono (curl_isGreatest hne).1 (show 3 ≤ curl (ext S n) by omega)
      rw [← pre_orbit] at hXY
      refine ⟨_, _, suffixRep_of_power hY (by norm_num) hXY, ?_⟩
      push_cast
      have := Real.goldenRatio_sq
      have := Real.goldenRatio_lt_two
      have hb : (0:ℝ) ≤ Y.length := by positivity
      nlinarith

/-! ## The relaxation sibling: square-ending, fourth-power-free, infinite -/

/-- Finite Fibonacci words: `0`, `01`, `010`, `01001`, … -/
def fibWord : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 => fibWord (n + 1) ++ fibWord n

/-- The infinite Fibonacci word `0100101001001…`. -/
def fibInf (i : ℕ) : ℕ := (fibWord (i + 1)).getD i 0

/-- Mignosi–Restivo–Salemi (1998), optimality: all sufficiently long prefixes of the Fibonacci
word end in a repetition of exponent `≥ φ² − ε`. -/
def Literature.fibonacci_prefix_repetitions : Prop :=
  ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∃ a b, SuffixRep fibInf n a b ∧ (goldenRatio ^ 2 - ε) * b ≤ a

/-- Karhumäki (1983): the Fibonacci word contains no fourth power. -/
def Literature.fibonacci_fourth_power_free : Prop :=
  ∀ i b, 0 < b → ¬ ∀ j < 3 * b, fibInf (i + j) = fibInf (i + j + b)

theorem endsInPower_of_suffixRep {w : ℕ → ℕ} {n a b : ℕ} (h : SuffixRep w n a b) (hab : 2 * b ≤ a) :
    EndsInPower (pre w n) 2 := by
  obtain ⟨hb, -, han, hper⟩ := h
  refine ⟨pre w (n - 2 * b), (List.range b).map (fun t => w (n - 2 * b + t)), ?_, ?_⟩
  · simp [List.range_eq_nil]; omega
  · rw [show n = n - 2 * b + b + b by omega, pre_add, pre_add]
    simp only [show n - 2 * b + b + b - 2 * b = n - 2 * b by omega, List.replicate_succ,
      List.replicate_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    congr 2
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    rw [hper (n - 2 * b + t) (by omega) (by omega)]
    congr 1; omega

theorem fibWord_le (n : ℕ) : (∀ x ∈ fibWord n, x ≤ 1) ∧ (∀ x ∈ fibWord (n + 1), x ≤ 1) := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro x hx
    simp only [fibWord, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih.2 x hx
    · exact ih.1 x hx

theorem fibInf_le (i : ℕ) : fibInf i ≤ 1 := by
  simp only [fibInf, List.getD_eq_getElem?_getD]
  cases h : (fibWord (i + 1))[i]? with
  | none => simp
  | some x => exact (fibWord_le _).1 x (List.mem_of_getElem? h)

/-- **Closed route.**  A binary infinite word all of whose long prefixes end in a square and in no
fourth power: exactly the two constraints an immortal `{2,3}` orbit satisfies apart from
"letter = exponent".  So the relaxation cannot prove CNC. -/
theorem relaxation_sibling (h1 : Literature.fibonacci_prefix_repetitions)
    (h2 : Literature.fibonacci_fourth_power_free) :
    ∃ w : ℕ → ℕ, (∀ i, w i ≤ 1) ∧ ∃ N, ∀ n ≥ N, 2 ≤ curl (pre w n) ∧ curl (pre w n) ≤ 3 := by
  refine ⟨fibInf, fibInf_le, ?_⟩
  have hε : (0:ℝ) < goldenRatio ^ 2 - 2 := by
    rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio]
  obtain ⟨N, hN⟩ := h1 _ hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, b, hrep, hab⟩ := hN n hn
  have hab' : 2 * b ≤ a := by
    have : ((2 * b : ℕ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  have hb := hrep.1
  have han := hrep.2.2.1
  refine ⟨curl_ge (endsInPower_of_suffixRep hrep hab'), ?_⟩
  by_contra hc
  have hne : pre fibInf n ≠ [] := by simp [pre, List.range_eq_nil]; omega
  obtain ⟨X, Y, hY, hXY⟩ := endsInPower_mono (curl_isGreatest hne).1 (show 4 ≤ _ by omega)
  obtain ⟨hb4, -, ha4, hper4⟩ := suffixRep_of_power hY (by norm_num) hXY
  apply h2 (n - 4 * Y.length) Y.length hb4
  intro j hj
  exact hper4 (n - 4 * Y.length + j) (by omega) (by omega)

/-- The binary word of length `len` whose `i`-th letter is bit `i` of `c`. -/
def bits (len c : ℕ) : List ℕ := (List.range len).map fun i => c / 2 ^ i % 2

/-- Binary words of length `n` whose prefixes of every length in `[7, n]` end in a square and in no
fourth power (curling number `2` or `3`). -/
def relaxedCount (n : ℕ) : ℕ :=
  ((List.range (2 ^ n)).filter fun c =>
    (List.range' 7 (n - 6)).all fun m => 2 ≤ curl ((bits n c).take m) && curl ((bits n c).take m) ≤ 3).length

/-- Believed: the relaxed survivors grow exponentially (ratio about 1.21 per
letter), so they cannot be classified into a few rigid families.  Evidence: `scripts/gijswijt/relax_count.py`
counts 1470 at `n = 30` and 420794 at `n = 60` (first letter fixed, so half of `relaxedCount`). -/
theorem relaxedCount_exponential (n : ℕ) : 2 ^ (n / 4) ≤ relaxedCount n := by
  sorry

/-- Reopen condition for the classification route: immortal orbits have linear factor
complexity, so the exact machine (not the relaxation) would be classifiable. -/
def ImmortalLowComplexity : Prop :=
  ∀ S, Immortal S → ∃ C, ∀ k n,
    ((List.range n).map fun i => (List.range k).map fun j => orbit S (i + j)).dedup.length ≤
      C * (k + 1)

/-- Currie–Rampersad (arXiv:0803.1189, §3): no infinite `7/3`-power-free binary word has a bound
`C` with a square of length `≤ C` beginning at every position. -/
def Literature.CurrieRampersad_not_squareful : Prop :=
  ¬ ∃ w : ℕ → ℕ, (∀ i, w i ≤ 1) ∧
    (∀ i a b, 0 < b → 7 * b ≤ 3 * a → ¬ ∀ j, j + b < a → w (i + j) = w (i + j + b)) ∧
    ∃ C, ∀ i, ∃ b, 0 < b ∧ 2 * b ≤ C ∧ ∀ j < b, w (i + j) = w (i + j + b)

/-! ## Side result: the square-ending threshold is exponent 3

Words in which every prefix past `L` ends in a square.  With exact cubes allowed and nothing
above exponent 3, exhaustive DFS reaches length 3000 (`scripts/gijswijt/relax_frac.py`, binary, `L = 8`);
cube-free, every search dies (`L = 4`: 15, `L = 8`: 21, `L = 14`: 55 binary; 22 and 51 ternary at
`L = 8, 12`).  Contrast Currie–Rampersad (arXiv:0803.1189): for squares *beginning* at every
position the binary threshold is `7/3`. -/

/-- Every binary word of length 16 has a prefix of length in `[5, 16]` that does not end in a
square-but-not-cube (i.e. whose curling number is not `2`). -/
theorem cubeFree_squareEnding_dies_four :
    ∀ c < 2 ^ 16, ∃ n ∈ List.range' 5 12, curl ((bits 16 c).take n) ≠ 2 := by
  native_decide

/-- Believed: for every `L`, cube-free square-ending binary words are finite.
Evidence: exhaustive DFS for `L ≤ 14` (maximum lengths 15, 21, 55 at `L = 4, 8, 14`). -/
theorem cubeFree_squareEnding_finite (L : ℕ) :
    ∃ N, ∀ c < 2 ^ N, ∃ n ∈ List.range' (L + 1) (N - L), curl ((bits N c).take n) ≠ 2 := by
  sorry

/-- Believed: an infinite binary word exists whose long prefixes all end in a
square and which has no factor of exponent `> 3`.  Evidence: DFS to length 3000 at `L = 8`. -/
theorem squareEnding_exponentThree_exists :
    ∃ w : ℕ → ℕ, (∀ i, w i ≤ 1) ∧ ∃ L, ∀ n > L, 2 ≤ curl (pre w n) ∧
      ∀ a b, SuffixRep w n a b → a ≤ 3 * b := by
  sorry

/-- Karhumäki, Lepistö, Plandowski, *Locally periodic versus globally periodic infinite words*,
JCTA 100 (2002), as stated in Saari (EJC 31, 2010, §1): if every long prefix ends in a square of
period `≤ 4`, the word is eventually periodic; aperiodic words exist at period bound `5`.  This is
the ending orientation of our side result, with a period bound in place of an exponent cap.
(Second-hand statement; the KLP paper itself is unread.) -/
def Literature.KarhumakiLepistoPlandowski : Prop :=
  ∀ w : ℕ → ℕ, (∃ B, ∀ i, w i ≤ B) →
    (∃ L, ∀ n > L, ∃ p, p ≤ 4 ∧ SuffixRep w n (2 * p) p) → EventuallyPeriodic w

/-- Believed: the side result survives a period bound of `7`.  Every long prefix
ends in a square of period `≤ 7`, and no factor has exponent `> 3`.  Evidence: binary DFS reaches
length 10000 at `L = 12` (`scripts/gijswijt/klp_dfs.py`).  The morphic witness needs period `13`
(`scripts/gijswijt/klp_period.py`).  So the exponent cap and KLP's period bound combine: KLP alone allows
period `5`, but with the cap the bounds `5` and `6` die (next theorem). -/
theorem squareEnding_exponentThree_period7 :
    ∃ w : ℕ → ℕ, (∀ i, w i ≤ 1) ∧ ∃ L, ∀ n > L, (∃ p, p ≤ 7 ∧ SuffixRep w n (2 * p) p) ∧
      ∀ a b, SuffixRep w n a b → a ≤ 3 * b := by
  sorry

/-- Believed: with exponent `≤ 3`, square periods `≤ 6` cannot be sustained.
Evidence: exhaustive binary DFS dies at lengths 58 (`L = 12`) and 66 (`L = 20`); at bound `5`,
at 38 and 46. -/
theorem squareEnding_exponentThree_period6_finite :
    ¬ ∃ w : ℕ → ℕ, (∀ i, w i ≤ 1) ∧ ∃ L, ∀ n > L, (∃ p, p ≤ 6 ∧ SuffixRep w n (2 * p) p) ∧
      ∀ a b, SuffixRep w n a b → a ≤ 3 * b := by
  sorry

/-! ## Sibling data -/

/-- The lossy exponent machine: append `code c` when the curling number is `c ∈ [2, M]`. -/
def lossyStep (M : ℕ) (code : ℕ → ℕ) (l : List ℕ) : Option (List ℕ) :=
  let c := curl l
  if 2 ≤ c ∧ c ≤ M then some (l ++ [code c]) else none

/-- Believed (computed by `scripts/gijswijt/lossy.py`): the code `2,3 ↦ 0`, `4 ↦ 1`
(merging squares and cubes) survives 2007 steps from a length-16 binary start, while CNC's best
length-16 start survives 118.  Non-injective codes live far longer. -/
theorem lossy001_long_tail :
    ((List.range 2007).foldl (fun o _ => o.bind (lossyStep 4 fun c => if c = 4 then 1 else 0))
      (some [0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1])).isSome := by
  sorry

end LeanFormalizations.Gijswijt
