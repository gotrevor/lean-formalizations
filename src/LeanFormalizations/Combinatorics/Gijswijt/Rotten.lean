/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.Seam

/-!
# CLSW's doubly-rotten conjecture via the seam lemma

Chaffin–Linderman–Sloane–Wilks (arXiv:1212.6102, §4.3) call `S` *rotten* if prefixing a 2 or a 3
shortens its tail, and *doubly rotten* if both do.  **Conjecture 22:** doubly rotten sequences do
not exist.  §4.5 also records that no `S` has both prefixes *lengthening* the tail.

**Seam view.**  By the seam lemma, a one-letter prefix `a` changes the orbit `V` of `S` only at a
*seam event*: a step `L` where `a :: V[:L]` is an exact power `Y^c` with `c > curl V[:L]`.  So
doubly rotten ⇒ *doubly active* (events for both letters), and the same holds for §4.5.

**Data** (`scripts/gijswijt/rotten.py`, CLSW tail convention).  The rotten counts reproduce CLSW Table 14
exactly through `n = 27`.  Every tail change has a seam event (0 violations).  **No start of length
≤ 27 is doubly active.**

**Partial proof.**  Same step: the two exact powers give `V[:L]` two periods `q, p` with
`cq = dp = L + 1`.  Fine–Wilf collapses them to `gcd(p, q)`, which forces `V[q−1] = V[p−1]`, but
those letters are the prefixed 2 and 3.  Different steps `L < M` with `p ≤ (c−1)q` fall the same
way.  The open case is `p > (c−1)q`.  Formalized: `not_seamEvent_both_same_step`,
`seamEvent_period_gap`, and both reductions (`conjecture22_of_not_doublyActive`,
`conjecture22_of_not_aliveDoublyActive`).

**The open case in data** (`scripts/gijswijt/rotten2.py`).  Dropping the requirement `c > curl`, starts
where *both* `2 :: V[:L]` and `3 :: V[:M]` are exact powers are very rare.  For lengths `8..20`
there are at most 4 per length (1 at `n = 20`), all built on the period-21 ladder (e.g. events
`(L, q, c) = (21, 11, 2)` for 2 and `(41, 21, 2)`, `(62, 21, 3)` for 3).  In every one, one of the
two powers only *ties* the curling number, `c = curl`.  Example: `V[:41]` is 21-periodic, so
`V[21] = V[0] = 2 = c`.  Conjectured mechanism for the open case: the larger period `p` forces
`V[L] = V[L − p]`, which pins `curl V[:L] = c`.
-/

namespace LeanFormalizations.Gijswijt

/-- `S` has tail exactly `t` (CLSW: the number of letters appended before a `1` would be). -/
def HasTail (S : List ℕ) (t : ℕ) : Prop :=
  curl (ext S t) = 1 ∧ ∀ s < t, curl (ext S s) ≠ 1

/-- Prefixing 2 and prefixing 3 both shorten the tail. -/
def DoublyRotten (S : List ℕ) : Prop :=
  ∃ t t₂ t₃, HasTail S t ∧ HasTail (2 :: S) t₂ ∧ HasTail (3 :: S) t₃ ∧ t₂ < t ∧ t₃ < t

/-- CLSW Conjecture 22 (open). -/
def CLSWConjecture22 : Prop := ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ DoublyRotten S

/-- A seam event for prefix letter `a` at step `s` of the orbit of `S`: `a :: ext S s` is an exact
`c`-th power with `c` above the curling number of `ext S s`. -/
def SeamEvent (S : List ℕ) (a s : ℕ) : Prop :=
  ∃ q c, 0 < q ∧ (ext S s).length + 1 = c * q ∧ curl (ext S s) < c ∧
    a :: ext S s = (List.replicate c ((a :: ext S s).take q)).flatten

def DoublyActive (S : List ℕ) : Prop := (∃ s, SeamEvent S 2 s) ∧ ∃ s, SeamEvent S 3 s

/-! ### Helpers -/

/-- A power `Y^c` has period `|Y|` (Mathlib's `List.HasPeriod`). -/
theorem hasPeriod_flatten_replicate (Y : List ℕ) (c : ℕ) :
    List.HasPeriod ((List.replicate c Y).flatten) Y.length := by
  rcases c with _ | c
  · simp [List.HasPeriod]
  · set Z := (List.replicate (c + 1) Y).flatten with hZ
    have ht : Z.take Y.length = Y := by
      rw [hZ, List.replicate_succ, List.flatten_cons, List.take_left' rfl]
    have hcomm : Y ++ Z = Z ++ Y := by
      have h1 : (List.replicate (c + 2) Y).flatten = Y ++ Z := by
        rw [List.replicate_succ, List.flatten_cons]
      have h2 : (List.replicate (c + 2) Y).flatten = Z ++ Y := by
        rw [List.replicate_succ', List.flatten_append]
        simp [hZ]
      rw [← h1, ← h2]
    unfold List.HasPeriod
    rw [ht, hcomm]
    exact List.prefix_append _ _

/-- A seam event with its witnesses: period `q`, exponent `c`. -/
def SeamEventWith (S : List ℕ) (a s q c : ℕ) : Prop :=
  0 < q ∧ (ext S s).length + 1 = c * q ∧ curl (ext S s) < c ∧
    a :: ext S s = (List.replicate c ((a :: ext S s).take q)).flatten

theorem seamEvent_iff {S : List ℕ} {a s : ℕ} : SeamEvent S a s ↔ ∃ q c, SeamEventWith S a s q c :=
  Iff.rfl

/-- Unpack a seam event: `c ≥ 2`, and `E = ext S s` has period `q` with `E[q-1] = a` (the letter
at index `q` of `a :: E` repeats the prefixed `a`). -/
theorem seamEvent_unpack {S : List ℕ} {a s q c : ℕ} (h : SeamEventWith S a s q c) :
    2 ≤ c ∧ List.HasPeriod (ext S s) q ∧ (ext S s)[q - 1]? = some a := by
  obtain ⟨hq, hlen, hc, hW⟩ := h
  set E := ext S s
  have hc2 : 2 ≤ c := by have := one_le_curl E; omega
  have hYlen : ((a :: E).take q).length = q := by
    rw [List.length_take, List.length_cons]
    have : q ≤ c * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  have hper : List.HasPeriod (a :: E) q := by
    have := hasPeriod_flatten_replicate ((a :: E).take q) c
    rwa [hYlen, ← hW] at this
  refine ⟨hc2, ?_, ?_⟩
  · exact hper.infix (List.suffix_cons a E).isInfix
  · have hqlt : q < (a :: E).length := by
      rw [List.length_cons, hlen]
      have : 2 * q ≤ c * q := Nat.mul_le_mul_right q hc2
      omega
    have hmod := (List.hasPeriod_iff_forall_getElem?_mod.1 hper) q hqlt
    rw [Nat.mod_self] at hmod
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simpa using hmod

/-- **An event only beats the curling number by one.**  `ext S s = E` ends in `(a E[:q-1])^(c-1)`
(drop the prefixed `a` from `(a E[:q-1])^c`), so `curl E ≥ c - 1`; with `curl E < c` this pins
`curl E = c - 1`, i.e. the orbit's next letter is `c - 1`. -/
theorem curl_add_one_of_seamEventWith {S : List ℕ} {a s q c : ℕ} (h : SeamEventWith S a s q c) :
    curl (ext S s) + 1 = c := by
  have hc2 := (seamEvent_unpack h).1
  obtain ⟨hq, hlen, hc, hW⟩ := h
  set E := ext S s
  set Y := (a :: E).take q with hY
  have hYcons : Y = a :: E.take (q - 1) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp [hY]
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hE : E = E.take (q - 1) ++ (List.replicate c' (a :: E.take (q - 1))).flatten := by
    have := hW
    rw [List.replicate_succ, List.flatten_cons] at this
    conv_rhs at this => rw [hYcons]
    simpa using this
  have hge : c' ≤ curl E := curl_ge ⟨E.take (q - 1), _, List.cons_ne_nil _ _, hE⟩
  omega

/-- **Fine–Wilf gap.**  Events for different letters at steps `s ≤ s'` (periods `q` at `s`, `p` at
`s'`) leave no room for Fine–Wilf on the earlier word: `|ext S s| + gcd(q, p) < p + q`.  With
`|ext S s| = cq - 1` this reads `p > (c - 1) q + gcd(q, p) - 1`; that is the open case. -/
theorem seamEvent_period_gap {S : List ℕ} {a b s s' q c p d : ℕ}
    (h₁ : SeamEventWith S a s q c) (h₂ : SeamEventWith S b s' p d) (hab : a ≠ b) (hss : s ≤ s') :
    (ext S s).length + Nat.gcd q p < p + q := by
  by_contra hcon
  have hq := h₁.1
  have hp := h₂.1
  obtain ⟨-, hperq, hqa⟩ := seamEvent_unpack h₁
  obtain ⟨-, hperp', hpb'⟩ := seamEvent_unpack h₂
  set E := ext S s
  obtain ⟨T, hT⟩ := ext_prefix S hss
  have hperp : List.HasPeriod E p := hperp'.infix (by rw [← hT]; exact (List.prefix_append _ _).isInfix)
  have hgq : Nat.gcd q p ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_left q p)
  have hgp : Nat.gcd q p ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_right q p)
  have hg : 0 < Nat.gcd q p := Nat.gcd_pos_of_pos_left p hq
  have hElen : p - 1 < E.length := by omega
  have hpb : E[p - 1]? = some b := by
    rw [← hpb', ← hT, List.getElem?_append_left hElen]
  have hperg := hperq.gcd hperp (by omega)
  have hmod : (q - 1) % Nat.gcd q p = (p - 1) % Nat.gcd q p := by
    have h1 : (q - 1) + 1 ≡ (p - 1) + 1 [MOD Nat.gcd q p] := by
      rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel hp]
      exact (Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_left q p)).trans
        (Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_right q p)).symm
    exact Nat.ModEq.add_right_cancel' 1 h1
  have e1 := (List.hasPeriod_iff_forall_getElem?_mod.1 hperg) (q - 1) (by omega)
  have e2 := (List.hasPeriod_iff_forall_getElem?_mod.1 hperg) (p - 1) (by omega)
  rw [hmod, ← e2, hqa, hpb] at e1
  exact hab (Option.some.inj e1)

/-- Either prefixing `a` leaves the curling number alone, or `a :: E` is an exact power whose
exponent beats `curl E` (the winning power must cover the whole word, since the prefix has
length one). -/
theorem curl_cons_eq_or_power (a : ℕ) (E : List ℕ) :
    curl (a :: E) = curl E ∨ ∃ q c, 0 < q ∧ E.length + 1 = c * q ∧ curl E < c ∧
      a :: E = (List.replicate c ((a :: E).take q)).flatten := by
  have hle : curl E ≤ curl (a :: E) := by
    rcases E with _ | ⟨x, E⟩
    · exact one_le_curl _
    · exact curl_le_of_suffix (List.suffix_cons a _) (List.cons_ne_nil _ _)
  rcases hle.eq_or_lt with heq | hlt
  · exact Or.inl heq.symm
  right
  obtain ⟨X, Y, hY, hXY⟩ := (curl_isGreatest (List.cons_ne_nil a E)).1
  set k := curl (a :: E) with hk
  set Yk := (List.replicate k Y).flatten with hYk
  have hYklen : Yk.length = k * Y.length := by simp [hYk]
  have hlenXY : (a :: E).length = X.length + Yk.length := by rw [hXY, List.length_append]
  have hgt : E.length < Yk.length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    have hsufYk : Yk <:+ a :: E := ⟨X, hXY.symm⟩
    have hs : Yk <:+ E :=
      List.suffix_of_suffix_length_le hsufYk (List.suffix_cons a E) hge
    obtain ⟨A, hA⟩ := hs
    have : k ≤ curl E := curl_ge ⟨A, Y, hY, hA.symm⟩
    omega
  have hX : X = [] := by
    rw [List.length_cons] at hlenXY
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hW : a :: E = Yk := by rw [hXY, hX, List.nil_append]
  have hYpos := List.length_pos_of_ne_nil hY
  have hkpos : 0 < k := by omega
  have htake : (a :: E).take Y.length = Y := by
    rw [hW, hYk]
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', List.replicate_succ, List.flatten_cons, List.take_left' rfl]
  refine ⟨Y.length, k, hYpos, ?_, hlt, ?_⟩
  · have := congrArg List.length hW
    rw [List.length_cons, hYklen] at this
    exact this
  · rw [htake]
    exact hW

/-- With no seam event for `a`, prefixing `a` shifts the orbit and keeps every curling number. -/
theorem ext_cons_of_no_event {S : List ℕ} {a : ℕ} (h : ∀ s, ¬ SeamEvent S a s) (t : ℕ) :
    ext (a :: S) t = a :: ext S t ∧ curl (ext (a :: S) t) = curl (ext S t) := by
  have hcurl : ∀ s, curl (a :: ext S s) = curl (ext S s) := by
    intro s
    rcases curl_cons_eq_or_power a (ext S s) with h' | h'
    · exact h'
    · exact absurd h' (h s)
  have hext : ext (a :: S) t = a :: ext S t :=
    ext_append_of_curl_eq (P := [a]) (W := S) (T := t) (fun s _ => hcurl s) t le_rfl
  exact ⟨hext, by rw [hext, hcurl]⟩

/-- `HasTail` is determined by the sequence of curling numbers. -/
theorem hasTail_unique_of_curl_eq {S S' : List ℕ} (h : ∀ t, curl (ext S' t) = curl (ext S t))
    {t t' : ℕ} (ht : HasTail S t) (ht' : HasTail S' t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd (by rw [h]; exact ht.1) (ht'.2 t hlt)
  · exact heq
  · exact absurd (by rw [← h]; exact ht'.1) (ht.2 t' hgt)

/-- **Reduction** (provable from the seam lemma): without seam events the prefixed orbit is the
original one shifted, so its tail is unchanged.  Hence never doubly active ⇒ Conjecture 22. -/
theorem conjecture22_of_not_doublyActive
    (h : ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ DoublyActive S) : CLSWConjecture22 := by
  intro S hS ⟨t, t₂, t₃, ht, ht₂, ht₃, hlt₂, hlt₃⟩
  apply h S hS
  constructor
  · by_contra hno
    have := hasTail_unique_of_curl_eq (fun u => (ext_cons_of_no_event (not_exists.mp hno) u).2) ht ht₂
    omega
  · by_contra hno
    have := hasTail_unique_of_curl_eq (fun u => (ext_cons_of_no_event (not_exists.mp hno) u).2) ht ht₃
    omega

/-- **Same step is impossible** (Fine–Wilf; provable). -/
theorem not_seamEvent_both_same_step {S : List ℕ} {s : ℕ}
    (h₂ : SeamEvent S 2 s) (h₃ : SeamEvent S 3 s) : False := by
  obtain ⟨q, c, h₂⟩ := h₂
  obtain ⟨p, d, h₃⟩ := h₃
  have hgap := seamEvent_period_gap h₂ h₃ (by decide) le_rfl
  have hc := (seamEvent_unpack h₂).1
  have hd := (seamEvent_unpack h₃).1
  have hlq := h₂.2.1
  have hlp := h₃.2.1
  have h2q : 2 * q ≤ c * q := Nat.mul_le_mul_right q hc
  have h2p : 2 * p ≤ d * p := Nat.mul_le_mul_right p hd
  have hg : 0 < Nat.gcd q p := Nat.gcd_pos_of_pos_left p h₂.1
  omega

/-- Believed: no `{2,3}` start is doubly active.  Evidence: exhaustive for start
lengths `≤ 27` (`scripts/gijswijt/rotten.py`); the same-step and small-period cases are proved by
Fine–Wilf (`not_seamEvent_both_same_step`, `seamEvent_period_gap`).

⚠️ This quantifies over *all* steps, including after the orbit has died (`ext` keeps going past
the first `1`), while `scripts/gijswijt/rotten.py` only scans up to death.  Conjecture 22 needs only the
alive version, `never_aliveDoublyActive` below, which is the real target.  A post-death event
would need a period longer than the whole pre-death orbit (the `1` must sit inside the root), so the
orbit would have to replay `a · V[:q-1]` wholesale after dying; a probe (uncapped curl, starts of
length `≤ 12`, 300 steps) found none. -/
theorem never_doublyActive :
    ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ DoublyActive S := by
  sorry

/-! ### Alive events: what Conjecture 22 actually needs -/

/-- A seam event at a step where the orbit of `S` is still alive (no `1` appended yet). -/
def AliveSeamEvent (S : List ℕ) (a s : ℕ) : Prop :=
  SeamEvent S a s ∧ ∀ u ≤ s, curl (ext S u) ≠ 1

def AliveDoublyActive (S : List ℕ) : Prop :=
  (∃ s, AliveSeamEvent S 2 s) ∧ ∃ s, AliveSeamEvent S 3 s

/-- At an alive step the curling number is at least `2`, so a winning exponent is at least `3`. -/
theorem three_le_of_alive {S : List ℕ} {a s q c : ℕ} (h : SeamEventWith S a s q c)
    (halive : curl (ext S s) ≠ 1) : 3 ≤ c := by
  have := curl_add_one_of_seamEventWith h
  have := one_le_curl (ext S s)
  omega

/-- A prefix that shortens the tail has an alive seam event, at a step before the new tail. -/
theorem exists_aliveSeamEvent_of_tail_lt {S : List ℕ} {a t tₐ : ℕ} (ht : HasTail S t)
    (hta : HasTail (a :: S) tₐ) (hlt : tₐ < t) : ∃ s ≤ tₐ, AliveSeamEvent S a s := by
  by_contra hno
  have hcurl : ∀ s ≤ tₐ, curl (a :: ext S s) = curl (ext S s) := by
    intro s hs
    rcases curl_cons_eq_or_power a (ext S s) with h' | h'
    · exact h'
    · exact absurd ⟨s, hs, h', fun u hu => ht.2 u (by omega)⟩ hno
  have hext : ext (a :: S) tₐ = a :: ext S tₐ :=
    ext_append_of_curl_eq (P := [a]) (W := S) (T := tₐ) (fun s hs => hcurl s hs.le) tₐ le_rfl
  have h1 := hta.1
  rw [hext, hcurl tₐ le_rfl] at h1
  exact ht.2 tₐ hlt h1

/-- **Reduction, alive form.**  Never alive-doubly-active ⇒ Conjecture 22. -/
theorem conjecture22_of_not_aliveDoublyActive
    (h : ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ AliveDoublyActive S) : CLSWConjecture22 := by
  intro S hS ⟨t, t₂, t₃, ht, ht₂, ht₃, hlt₂, hlt₃⟩
  obtain ⟨s₂, -, h₂⟩ := exists_aliveSeamEvent_of_tail_lt ht ht₂ hlt₂
  obtain ⟨s₃, -, h₃⟩ := exists_aliveSeamEvent_of_tail_lt ht ht₃ hlt₃
  exact h S hS ⟨⟨s₂, h₂⟩, ⟨s₃, h₃⟩⟩

theorem never_aliveDoublyActive_of_never_doublyActive
    (h : ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ DoublyActive S) :
    ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ AliveDoublyActive S :=
  fun S hS ⟨⟨s₂, h₂⟩, ⟨s₃, h₃⟩⟩ => h S hS ⟨⟨s₂, h₂.1⟩, ⟨s₃, h₃.1⟩⟩

/-- Believed (`scripts/gijswijt/rotten_roots.py`): **every alive seam event in a doubly
active orbit has period `≥ 18`.**  An alive event `(a, L, q, c)` pins `V[:L] = Y'(aY')^(c−1)`, so
enumerating the root `Y'` (`|Y'| = q − 1`) covers every start of any length (up to `cq − 1`) whose
orbit has such an event.  For each root, run the orbit to death and look for an alive event for the
other letter.  None exists for `q ≤ 17` with `c ∈ {3, 4, 5}` (655,252 roots), nor for `q ≤ 21` with
`c ∈ {3, 4}` (6.6 million roots).  CLSW checked doubly-rottenness directly for starts of length
`≤ 34`; this covers different, longer starts whose events have short periods. -/
theorem aliveDoublyActive_periods_ge_eighteen {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3)
    {a s q c : ℕ} (ha : a = 2 ∨ a = 3) (he : AliveSeamEvent S a s) (hw : SeamEventWith S a s q c)
    (hq : q ≤ 17) : ¬ ∃ s', AliveSeamEvent S (5 - a) s' := by
  sorry

private theorem cons_power_append (a : ℕ) (T : List ℕ) (n : ℕ) :
    (List.replicate n (a :: T)).flatten ++ [a] = a :: (List.replicate n (T ++ [a])).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ih, List.replicate_succ,
      List.flatten_cons]
    simp

/-- **Echo lemma.**  At a seam event `a :: E = Y^c`, the orbit's next letter is `curl E = c − 1`
(`curl_add_one_of_seamEventWith`).  If that letter equals `a`, the q-run continues and
`E ++ [a] = (Y' ++ [a])^c` is itself a `c`-th power.  For `a = 3, c = 4` the orbit appends a `4`
next and dies. -/
theorem echo_power {E Y : List ℕ} {a c : ℕ} (hc : 0 < c) (hY : Y ≠ [])
    (hE : a :: E = (List.replicate c Y).flatten) :
    E ++ [a] = (List.replicate c (Y.tail ++ [a])).flatten := by
  obtain ⟨y, T, rfl⟩ := List.exists_cons_of_ne_nil hY
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hya : y = a := by
    rw [List.replicate_succ, List.flatten_cons, List.cons_append] at hE
    exact (List.cons.inj hE).1.symm
  subst hya
  have := congrArg (· ++ [y]) hE
  simp only [List.cons_append] at this
  rw [cons_power_append] at this
  simpa using this

/-! ### The open case collapses to one configuration (2026-10-09)

Two alive events, `(a, L, q, c)` at step `s` and `(b, M, p, d)` at step `s' > s`, with `a ≠ b`.
Write `E = ext S s = Y'(aY')^(c−1)` (`|E| = L = cq − 1`) and `F = ext S s' = Z'(bZ')^(d−1)`.

* **Last-copy lemma** (`lastCopy_ge`): positions `(c−1)q + i`, `i < q − 1`, lie in the last copy of
  `Y'`; when they are generated, the word before each is `q`-periodic of length `≥ (c−1)q`, so its
  curling number is `≥ c − 1`, and periodicity copies that letter back to `E[i]`.  So every letter
  of `Y'` is `≥ c − 1`.
* **Root-letter lemma** (`rootLetter_le`): if the root letter at `(c−1)q − 1` is generated, it is the
  curling number of `Y'(aY')^(c−2)`, a suffix of `E`, so `a ≤ curl E = c − 1`.
* **Alive letters** (`alive_letters`): an alive `{2,3}` orbit never writes a `4` (the step after
  a first `4` has curling number `1`).

The case split, with `p > (c−1)q` from `seamEvent_period_gap`:
1. `(d−1)p ≥ 2p > L + 1 > |S|`, so the last-copy lemma applies to the later event: every letter
   of `Z'` is in `[d − 1, 3]`, giving `d ≤ 4`.  The root-letter lemma gives `b + 1 ≤ d`.
2. `d = 4` forces `Z' = 3^(p−1)`, hence `E = 3^L`.  Then the tie lemma gives `q = 1`, `L ∈ {2, 3}`,
   and the orbit writes `332 → 1` or `3333 → 4`, a contradiction either way.
3. So `d = 3`, `b = 2`, `a = 3`.  `c = 4` dies by `echo_power`.  So `c = 3`, and the root-letter
   lemma forces the start to hold two periods: `2q ≤ |S|`.

**What is left** (`no_reduced_configuration`): a `3`-event `Y'3Y'3Y'` (curl 2) whose start holds
`Y'3Y'3`, then a `2`-event `Z'2Z'2Z'` with `p > 2q`.  The later `2`-event would make the orbit
regenerate its own start twice, after a `2`.  Data (`scripts/gijswijt/rotten_reduced_roots.py`): for every
root with `q ≤ 27` (94 million roots with `curl(Y'3Y'3Y') = 2`), the orbit never makes `2 :: V[:M]` a
power of *any* exponent `≥ 2`.  The mirrored family (`2`-event first, then `3`-powers) does have
such powers, e.g. `Y' = 223`, `M = 41`, which shows that the probe can find them. -/

/-- A generated letter is the curling number of the word before it. -/
theorem ext_getD_generated (S : List ℕ) {s j : ℕ} (h₁ : S.length ≤ j) (h₂ : j < (ext S s).length) :
    (ext S s).getD j 0 = curl ((ext S s).take j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = S.length + n := ⟨j - S.length, by omega⟩
  rw [length_ext] at h₂
  have hpre := ext_prefix S (show n + 1 ≤ s by omega)
  have hlen : (ext S (n + 1)).length = S.length + n + 1 := by rw [length_ext]; omega
  have htake : (ext S s).take (S.length + n) = ext S n := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.take_append_of_le_length (by omega)]
    simp [ext, length_ext]
  rw [htake]
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.getD_append _ _ _ _ (by omega)]
  simp [ext, length_ext]

/-- **Alive letters.**  While alive, the orbit of a `{2,3}` start writes only `2`s and `3`s. -/
theorem alive_letters {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s : ℕ}
    (halive : ∀ u ≤ s, curl (ext S u) ≠ 1) : ∀ x ∈ ext S s, x = 2 ∨ x = 3 := by
  induction s with
  | zero => exact hS
  | succ s ih =>
    have ih' := ih (fun u hu => halive u (by omega))
    intro x hx
    rw [ext, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih' x hx
    · have h1 := halive s (by omega)
      have h2 := one_le_curl (ext S s)
      by_contra hne
      have hnot : curl (ext S s) ∉ ext S s := by
        intro hm
        rcases ih' _ hm with h | h <;> omega
      have := curl_append_fresh hnot
      exact halive (s + 1) le_rfl (by rw [ext]; exact this)

private theorem periodic_eq_power {V : List ℕ} {q : ℕ} (hV : V.HasPeriod q) :
    ∀ k, V.length = k * q → V = (List.replicate k (V.take q)).flatten := by
  intro k
  induction k generalizing V with
  | zero => intro h; simp at h; simp [h]
  | succ k ih =>
    intro hlen
    have hd : (V.drop q).HasPeriod q := hV.infix (List.drop_suffix _ _).isInfix
    have hdl : (V.drop q).length = k * q := by rw [List.length_drop]; rw [hlen, Nat.succ_mul]; omega
    have e := ih hd hdl
    have htk : (V.drop q).take q = V.take q ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact Or.inr h
      left
      have hp := List.prefix_iff_eq_take.1 (hV.drop_prefix q)
      rw [hp, List.take_take, hdl]
      congr 1
      have : q ≤ k * q := Nat.le_mul_of_pos_left q h
      omega
    rw [List.replicate_succ, List.flatten_cons]
    conv_lhs => rw [← List.take_append_drop q V]
    congr 1
    rcases htk with h | h
    · rw [e, h]
    · subst h; simp at hdl ⊢; omega

private theorem getD_eq_of_hasPeriod {E : List ℕ} {q : ℕ} (hE : E.HasPeriod q) {j : ℕ} (hj : j < E.length) :
    E.getD j 0 = E.getD (j % q) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    (List.hasPeriod_iff_forall_getElem?_mod.1 hE) j hj]

/-- **Last-copy lemma.**  If the last copy of the root is generated, every letter of the root is
at least `c − 1`. -/
theorem lastCopy_ge {S : List ℕ} {a s q c : ℕ} (h : SeamEventWith S a s q c)
    (hlen : S.length ≤ (c - 1) * q) : ∀ i < q - 1, c - 1 ≤ (ext S s).getD i 0 := by
  intro i hi
  obtain ⟨hc2, hper, -⟩ := seamEvent_unpack h
  obtain ⟨hq, hElen, -, -⟩ := h
  set E := ext S s with hEdef
  set j := (c - 1) * q + i with hj
  have hcq : (c - 1) * q + q = c * q := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [Nat.succ_mul]
  have hq1 : q ≤ (c - 1) * q := Nat.le_mul_of_pos_left q (by omega)
  have hjlt : j < E.length := by omega
  have hmod : j % q = i := by
    rw [hj, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [← hmod, ← getD_eq_of_hasPeriod hper hjlt, ext_getD_generated S (by omega) hjlt]
  set W := E.take j with hW
  have hWlen : W.length = j := by rw [hW, List.length_take]; omega
  set V := W.drop i with hV
  have hVper : V.HasPeriod q :=
    hper.infix ((List.drop_suffix i W).isInfix.trans (List.take_prefix j E).isInfix)
  have hVlen : V.length = (c - 1) * q := by rw [hV, List.length_drop, hWlen]; omega
  have hVeq := periodic_eq_power hVper (c - 1) hVlen
  apply curl_ge
  refine ⟨W.take i, V.take q, ?_, ?_⟩
  · apply List.ne_nil_of_length_pos
    rw [List.length_take]
    have : q ≤ V.length := by rw [hVlen]; exact hq1
    omega
  · rw [← hVeq, hV, List.take_append_drop]

/-- **Root-letter lemma.**  If the last root letter `a` is generated, then `a < c`. -/
theorem rootLetter_le {S : List ℕ} {a s q c : ℕ} (h : SeamEventWith S a s q c)
    (hlen : S.length + 1 ≤ (c - 1) * q) : a + 1 ≤ c := by
  have htie := curl_add_one_of_seamEventWith h
  obtain ⟨hc2, hper, hqa⟩ := seamEvent_unpack h
  obtain ⟨hq, hElen, -, -⟩ := h
  set E := ext S s with hEdef
  set j := (c - 1) * q - 1 with hj
  have hcq : (c - 1) * q + q = c * q := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [Nat.succ_mul]
  have hq1 : q ≤ (c - 1) * q := Nat.le_mul_of_pos_left q (by omega)
  have hjlt : j < E.length := by omega
  have hmod : j % q = q - 1 := by
    obtain ⟨c', hc'⟩ : ∃ c', c - 1 = c' + 1 := ⟨c - 2, by omega⟩
    have : j = c' * q + (q - 1) := by rw [hj, hc', Nat.succ_mul]; omega
    rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hEa : E.getD j 0 = a := by
    rw [getD_eq_of_hasPeriod hper hjlt, hmod, List.getD_eq_getElem?_getD, hqa]; rfl
  replace hEa : curl (E.take j) = a := by
    rw [← ext_getD_generated S (by omega) hjlt]; exact hEa
  have hsuf : E.take j <:+ E := by
    have hp := List.prefix_iff_eq_take.1 (hper.drop_prefix q)
    rw [List.length_drop] at hp
    have : E.length - q = j := by omega
    rw [this] at hp
    rw [← hp]
    exact List.drop_suffix _ _
  rcases eq_or_ne (E.take j) [] with h0 | h0
  · rw [h0] at hEa
    have : curl ([] : List ℕ) = 1 := by decide
    omega
  · have := curl_le_of_suffix hsuf h0
    omega

private theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

private theorem prefix_getD {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {k : ℕ} (hk : k < l₁.length) :
    l₂.getD k 0 = l₁.getD k 0 := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hk

/-- An alive `{2,3}` orbit writes only `2`s and `3`s, so every curling number before the last
alive step is `2` or `3`. -/
private theorem curl_two_or_three {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s' u : ℕ}
    (halive : ∀ v ≤ s', curl (ext S v) ≠ 1) (hu : u < s') :
    curl (ext S u) = 2 ∨ curl (ext S u) = 3 :=
  alive_letters hS (s := u + 1) (fun v hv => halive v (by omega)) _
    (by rw [ext]; exact List.mem_append_right _ (List.mem_singleton_self _))

/-- The ordered collapse: alive events `(a, s, q, c)` then `(b, s', p, d)` for different letters
force `a = 3`, `b = 2`, `c = d = 3`, `2q ≤ |S|` and `2q < p`. -/
theorem reduced_of_ordered {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3)
    {a b s s' q c p d : ℕ} (hab : a ≠ b) (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) (hss : s < s')
    (h₁ : SeamEventWith S a s q c) (h₂ : SeamEventWith S b s' p d)
    (halive : ∀ u ≤ s', curl (ext S u) ≠ 1) :
    a = 3 ∧ b = 2 ∧ c = 3 ∧ d = 3 ∧ 2 * q ≤ S.length ∧ 2 * q < p := by
  have hc3 := three_le_of_alive h₁ (halive s hss.le)
  have hd3 := three_le_of_alive h₂ (halive s' le_rfl)
  have hgap := seamEvent_period_gap h₁ h₂ hab hss.le
  have htie := curl_add_one_of_seamEventWith h₁
  obtain ⟨-, hperE, hEa⟩ := seamEvent_unpack h₁
  have hq := h₁.1
  have hL := h₁.2.1
  have hp := h₂.1
  have hM := h₂.2.1
  have hg := Nat.gcd_pos_of_pos_left p hq
  have hEF := ext_prefix S hss.le
  have hletF := alive_letters hS halive
  set E := ext S s with hEdef
  set F := ext S s' with hFdef
  have hElen : E.length = S.length + s := length_ext S s
  have hFlen : F.length = S.length + s' := length_ext S s'
  have hcq : (c - 1) * q + q = c * q := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [Nat.succ_mul]
  have hq1 : 2 * q ≤ (c - 1) * q := Nat.mul_le_mul_right q (by omega)
  have hc1 : 2 ≤ (c - 1) * q := (Nat.le_mul_of_pos_right (c - 1) hq).trans' (by omega)
  have hpq : (c - 1) * q < p := by omega
  have hdp : 3 * p ≤ d * p := Nat.mul_le_mul_right p hd3
  have hdp' : 2 * p ≤ (d - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hss2 : s + 2 ≤ s' := by omega
  -- the later event's root letters lie in `[d - 1, 3]`
  have hlc : ∀ i < p - 1, d - 1 ≤ F.getD i 0 := lastCopy_ge h₂ (by omega)
  have hF3 : ∀ i < p - 1, F.getD i 0 = 2 ∨ F.getD i 0 = 3 :=
    fun i hi => hletF _ (getD_mem_of_lt (by omega))
  have hd4 : d ≤ 4 := by
    have h1 := hlc 0 (by omega)
    rcases hF3 0 (by omega) with h | h <;> omega
  have hbd := rootLetter_le h₂ (by omega)
  have hEa' : E.getD (q - 1) 0 = a := by rw [List.getD_eq_getElem?_getD, hEa]; rfl
  -- the letter right after `E`
  have hnext : curl E = 2 ∨ curl E = 3 := curl_two_or_three hS halive hss
  have hext1 : ext S (s + 1) = E ++ [curl E] := rfl
  have hfour : ∀ u, u + 1 < s' → ¬ 4 ≤ curl (ext S u) := by
    intro u hu h4
    rcases curl_two_or_three hS halive (u := u) (by omega) with h | h <;> omega
  rcases (show d = 3 ∨ d = 4 by omega) with hd | hd
  · -- `d = 3`
    have hb2 : b = 2 := by omega
    have ha3 : a = 3 := by omega
    subst hb2 ha3
    have hc : c = 3 ∨ c = 4 := by omega
    rcases hc with hc | hc
    · refine ⟨rfl, rfl, hc, hd, ?_, by omega⟩
      by_contra hlt
      have := rootLetter_le h₁ (by omega)
      omega
    · exfalso
      subst hc
      have hW : 3 :: E = (List.replicate 4 ((3 :: E).take q)).flatten := h₁.2.2.2
      have hYlen : ((3 :: E).take q).length = q := by
        rw [List.length_take, List.length_cons]; omega
      have hecho := echo_power (by omega) (List.ne_nil_of_length_pos (by omega)) hW
      apply hfour (s + 1) (by omega)
      rw [hext1, show curl E = 3 by omega, hecho]
      exact curl_ge ⟨[], ((3 :: E).take q).tail ++ [3], by simp, by simp⟩
  · -- `d = 4`: the later root is all `3`s, hence so is `E`
    exfalso
    have hF3' : ∀ i < p - 1, F.getD i 0 = 3 := by
      intro i hi
      have := hlc i hi
      rcases hF3 i hi with h | h <;> omega
    have hEall : ∀ k < E.length, E.getD k 0 = 3 := by
      intro k hk
      have hkq : k % q < q := Nat.mod_lt k hq
      have hkq' : k % q ≤ k := Nat.mod_le k q
      rw [getD_eq_of_hasPeriod hperE hk, ← prefix_getD hEF (by omega)]
      exact hF3' _ (by omega)
    have ha3 : a = 3 := by
      rw [← hEa']; exact hEall _ (by omega)
    have hErep : E = List.replicate E.length 3 := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
      have := hEall k hk
      rwa [List.getD_eq_getElem _ _ hk] at this
    have hcurlE : E.length ≤ curl E :=
      curl_ge ⟨[], [3], by simp, by conv_lhs => rw [hErep]
                                    simp⟩
    have hq1' : q = 1 := by
      by_contra hne
      have := Nat.mul_le_mul_left c (show 2 ≤ q by omega)
      omega
    subst hq1'
    rw [Nat.mul_one] at hL
    rcases hnext with h2 | h3
    · have hE : E = [3, 3] := by
        have hl : E.length = 2 := by omega
        rw [hErep, hl]; rfl
      apply halive (s + 1) (by omega)
      rw [hext1, h2, hE]
      exact curl_append_fresh (by simp)
    · have hE : E = [3, 3, 3] := by
        have hl : E.length = 3 := by omega
        rw [hErep, hl]; rfl
      apply hfour (s + 1) (by omega)
      rw [hext1, h3, hE]
      exact curl_ge ⟨[], [3], by simp, rfl⟩

/-- **The collapse.**  An alive doubly active `{2,3}` start has an alive `3`-event of exponent `3`
whose start holds two periods, followed by an alive `2`-event of exponent `3` with a longer period. -/
theorem aliveDoublyActive_reduced {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3)
    (h : AliveDoublyActive S) :
    ∃ s q s' p, s < s' ∧ AliveSeamEvent S 3 s ∧ SeamEventWith S 3 s q 3 ∧ 2 * q ≤ S.length ∧
      AliveSeamEvent S 2 s' ∧ SeamEventWith S 2 s' p 3 ∧ 2 * q < p := by
  obtain ⟨⟨s₂, h₂⟩, ⟨s₃, h₃⟩⟩ := h
  obtain ⟨q₂, c₂, hw₂⟩ := h₂.1
  obtain ⟨q₃, c₃, hw₃⟩ := h₃.1
  rcases lt_trichotomy s₂ s₃ with hlt | heq | hgt
  · obtain ⟨h, -⟩ := reduced_of_ordered hS (by decide) (Or.inl rfl) (Or.inr rfl) hlt hw₂ hw₃ h₃.2
    omega
  · subst heq
    exact (not_seamEvent_both_same_step h₂.1 h₃.1).elim
  · obtain ⟨-, -, hc, hd, hq, hp⟩ :=
      reduced_of_ordered hS (by decide) (Or.inr rfl) (Or.inl rfl) hgt hw₃ hw₂ h₂.2
    subst hc hd
    exact ⟨s₃, q₃, s₂, q₂, hgt, h₃, hw₃, hq, h₂, hw₂, hp⟩

/-- **Open: the reduced configuration never occurs.**  This is all that stands between the
machinery above and CLSW Conjecture 22. -/
theorem no_reduced_configuration {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s q s' p : ℕ}
    (hss : s < s') (h₃ : AliveSeamEvent S 3 s) (hw₃ : SeamEventWith S 3 s q 3) (hq : 2 * q ≤ S.length)
    (h₂ : AliveSeamEvent S 2 s' ) (hw₂ : SeamEventWith S 2 s' p 3) (hp : 2 * q < p) : False := by
  sorry

/-- Believed (`scripts/gijswijt/rotten_reduced_roots.py`, every root with `q ≤ 27`, orbit
capped at 400 steps past `L`; with the cap counted, every orbit for `q ≤ 27` dies inside it, so
the search is exhaustive): after a reduced `3`-event, `2 :: V[:M]` is never an exact power of
any exponent `≥ 2`.  This is stronger than `no_reduced_configuration`, which needs only exponent
`3` with `curl V[:M] = 2`. -/
theorem reduced_no_later_two_power {S : List ℕ} (hS : ∀ x ∈ S, x = 2 ∨ x = 3) {s q : ℕ}
    (h₃ : AliveSeamEvent S 3 s) (hw₃ : SeamEventWith S 3 s q 3) (hq : 2 * q ≤ S.length) (hq' : q ≤ 27)
    {s' p d : ℕ} (hss : s < s') (halive : ∀ u ≤ s', curl (ext S u) ≠ 1) (hp : 0 < p) (hd : 2 ≤ d)
    (hlen : (ext S s').length + 1 = d * p) :
    2 :: ext S s' ≠ (List.replicate d ((2 :: ext S s').take p)).flatten := by
  sorry

/-- **Open (the real target for Conjecture 22).**  No `{2,3}` start has alive seam events for both
letters.  Follows from `aliveDoublyActive_reduced` and `no_reduced_configuration`; the notes below
predate the collapse.

What is proved around it.  Write the two events as `(L, q, c)` for letter `a` and `(M, p, d)` for
`b ≠ a`, `L ≤ M`, with `L = |V[:L]|` the earlier word length, `V` the orbit.
* `curl_add_one_of_seamEventWith`: an event beats the curling number by exactly one,
  `curl V[:L] = c - 1`, because `V[:L]` ends in `(a V[:q-1])^(c-1)`.  So the orbit's next letter is
  `c - 1`, and alive ⇒ `c, d ≥ 3` (`three_le_of_alive`).
* `seamEvent_period_gap`: `L + gcd(q,p) < p + q`, i.e. `p ≥ (c-1) q + gcd(q,p)`.  Open case only.

What the data says (`{2,3}` starts of length `8..23`, events up to death; probe scripts were
throwaway).  Alive single-letter events are rare (tens per length, out of `2^n`).  Pairs "alive
event for one letter + exact power `b V[:M]` of any exponent for the other" number at most 4 per
length and none for `n ≥ 20`.  Two families:
* the `b`-power comes *first* with exponent `2` (`(M, p, d) = (11, 6, 2)`, `(13, 7, 2)`,
  `(19, 10, 2)`, all with `curl V[:M] = 3`) and the alive `2`-event is the period-21 ladder
  `(62, 21, 3)`.  Aliveness alone kills these, since an alive event needs exponent `≥ 3`;
* the `b`-power comes *later*: `S = 2232223222` has the alive `2`-event `(11, 4, 3)` and
  `3`-powers `(41, 21, 2)`, `(62, 21, 3)`, the latter only tying (`curl V[:62] = 3`).

Lessons for the open case `p ≥ (c-1) q + gcd`:
* It splits at `p ≤ L` versus `p > L`.  If `p ≤ L`, `V[L] = V[L - p]` with `0 ≤ L - p ≤ q - 2`, so
  the letter `c - 1` occurs in `V[:q-1]`, and `b = V[p-1] = V[r]` with
  `r = p - 1 - (c-1) q ∈ [0, q-2]`.  Never observed.
* The only observed configuration has `p > L` (`p = 21 > L = 11`), where `V[L - p]` does not
  exist, so the conjectured mechanism "`V[L] = V[L - p]` pins `curl V[:L] = c`" cannot be the
  reason there.  The tie at `M = 62` is local: `W' = V[:20]` ends in `222`, a cube, so
  `curl V[:62] ≥ 3 = d`.  A proof for `p > L` must explain why `W' = V[:p-1]`, which begins with
  `V[:L+1] = U'(aU')^(c-1)(c-1)`, always ends in a `d`-th power suffix.
* Cheap constraints (any case): `V[kp-1] = b` for `1 ≤ k ≤ d - 1` and
  `V[:kp-1] = W'(bW')^(k-1)`, so whenever `(d-1) p - 1 ≥ |S|` the orbit forces `b ≥ d - 2`, i.e.
  `d ≤ 5`; symmetrically `c ≤ a + 2` when `(c-1) q - 1 ≥ |S|`.  Combined with `c, d ≥ 3` this
  leaves finitely many exponent pairs, but the periods stay unbounded. -/
theorem never_aliveDoublyActive :
    ∀ S : List ℕ, (∀ x ∈ S, x = 2 ∨ x = 3) → ¬ AliveDoublyActive S := by
  intro S hS h
  obtain ⟨s, q, s', p, hss, h₃, hw₃, hq, h₂, hw₂, hp⟩ := aliveDoublyActive_reduced hS h
  exact no_reduced_configuration hS hss h₃ hw₃ hq h₂ hw₂ hp

end LeanFormalizations.Gijswijt
