/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2GameDefs

/-!
# HKLT Problem 2: semantics and soundness of the level-state game

`Sem k T rem`: no *completion* of the state covers it.  A completion places one class for each
family in `rem` at level `k` (a point of `T` and a residue `(α, β)`), and, for every family `f` and
every relative depth `t ∈ [1, N]` with `i0 f ≤ k + t`, one class at a level-`(k + t)` point below a
point of `T` (`(i, m)`: point `i`, `2`-adic digits `m mod 2^t`).  It covers if every leaf
`(i, n, u, v)` (`n < 2^N`, cell `(u, v)` of `T[i]`) lies in a placed class.

Soundness of each certificate step (`sem_of_entryOK`):
* `sem_leaf`: the weighted union bound.  A class of family `f` at relative depth `t` carries weight
  at most `2^(N−t) sMax f` of the `2^N`-fold lifted weight, and the depths stop at `N`, so the
  geometric tail is strictly short; the certificate `Σ_f sMax f · cap4 f ≤ 4 · tot` then forces
  `sMax (0,0) = 0`, contradicting `tot > 0`.
* `sem_branch`: case split on the placement of the first family in `rem` (non-first-occurrence
  points by swapping two equal points; classes missing the point by monotonicity).
* `sem_next`: one level down (every point splits into two).
* `sem_embed`, `sem_sym`: monotonicity under an injection of points, and invariance under a cell
  map preserving the class structure (`S₃ ≀ S₃` on `ℤ/9`, any map on `ℤ/5`).
-/

namespace LeanFormalizations.CoveringSmooth235.P2Game

open Finset

/-- Cell `(u, v)` is uncovered at the point. -/
def mem (W : Pt) (u v : ℕ) : Prop := memB W u v = true

/-- Cell `(u, v)` lies in the class `(f, α, β)`. -/
def inCls (f : Fam) (α β u v : ℕ) : Prop := u % 3 ^ f.1 = α ∧ v % 5 ^ f.2 = β

instance (f : Fam) (α β u v : ℕ) : Decidable (inCls f α β u v) := by
  unfold inCls; infer_instance

/-- The completion `(N, lvl, deep)` covers the state `(k, T, rem)`. -/
def Covers (k : ℕ) (T : St) (rem : List Fam) (N : ℕ) (lvl : Fam → ℕ × ℕ × ℕ)
    (deep : Fam → ℕ → ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∀ i u v n, u < 9 → v < 5 → mem (T.getD i []) u v → n < 2 ^ N →
    (∃ f ∈ rem, (lvl f).1 = i ∧ inCls f (lvl f).2.1 (lvl f).2.2 u v) ∨
    (∃ f ∈ fams, ∃ t, 1 ≤ t ∧ t ≤ N ∧ i0 f ≤ k + t ∧ (deep f t).1 = i ∧
      n % 2 ^ t = (deep f t).2.1 ∧ inCls f (deep f t).2.2.1 (deep f t).2.2.2 u v)

/-- **No completion covers the state.** -/
def Sem (k : ℕ) (T : St) (rem : List Fam) : Prop :=
  ∀ N lvl deep, ¬ Covers k T rem N lvl deep

/-! ### Basic facts -/

theorem mem_nil (u v : ℕ) : ¬ mem [] u v := by simp [mem, memB, row]

theorem lt_of_mem {T : St} {i u v : ℕ} (h : mem (T.getD i []) u v) : i < T.length := by
  by_contra hi
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact mem_nil u v h

theorem nodupB_iff (g : List ℕ) : nodupB g = true ↔ g.Nodup := by
  induction g with
  | nil => simp [nodupB]
  | cons x l ih => simp [nodupB, ih, List.nodup_cons]

theorem subPt_mem {A B : Pt} (h : subPt A B = true) {u v : ℕ} (hu : u < 9) (hm : mem A u v) :
    mem B u v := by
  simp only [subPt, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h u hu
  simp only [mem, memB] at hm ⊢
  have h2 := congrArg (fun x => x.testBit v) this
  simp only [Nat.testBit_land, hm, Bool.true_and] at h2
  exact h2

/-! ### Embedding -/

theorem sem_embed {k : ℕ} {E T : St} {rem : List Fam} {g : List ℕ} (h : embOK E T g = true)
    (hE : Sem k E rem) : Sem k T rem := by
  simp only [embOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, nodupB_iff] at h
  obtain ⟨⟨hlen, hnd⟩, hj⟩ := h
  intro N lvl deep hc
  have key : ∀ i < E.length, g.idxOf (g.getD i 0) = i := by
    intro i hi
    have hi' : i < g.length := by omega
    have := List.get_idxOf hnd ⟨i, hi'⟩
    rw [List.getD_eq_getElem _ _ hi']
    simpa using this
  apply hE N (fun f => (g.idxOf (lvl f).1, (lvl f).2)) (fun f t => (g.idxOf (deep f t).1, (deep f t).2))
  intro i u v n hu hv hm hn
  have hi := lt_of_mem hm
  obtain ⟨hgi, hsub⟩ := hj i hi
  rcases hc (g.getD i 0) u v n hu hv (subPt_mem hsub hu hm) hn with
    ⟨f, hf, h1, h2⟩ | ⟨f, hf, t, ht1, ht2, ht3, h4, h5, h6⟩
  · exact Or.inl ⟨f, hf, by simp only; rw [h1, key i hi], h2⟩
  · exact Or.inr ⟨f, hf, t, ht1, ht2, ht3, by simp only; rw [h4, key i hi], h5, h6⟩

/-! ### Symmetry -/

theorem testBit_foldr_lor (l : List ℕ) (w : ℕ) :
    (l.foldr (· ||| ·) 0).testBit w = true ↔ ∃ x ∈ l, x.testBit w = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_lor, ih]

theorem testBit_colImg (τ : List ℕ) (x w : ℕ) :
    (colImg τ x).testBit w = true ↔ ∃ v < 5, x.testBit v = true ∧ τ.getD v 0 = w := by
  unfold colImg
  rw [testBit_foldr_lor]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hb⟩
    by_cases hx : x.testBit v = true
    · simp only [hx, ite_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      exact ⟨v, hv, hx, hb⟩
    · simp [hx] at hb
  · rintro ⟨v, hv, hx, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, by simp [hx]⟩

theorem mem_img {r τ : List ℕ} {W : Pt} {u' v' : ℕ} (hu : u' < 9) (h : mem (img r τ W) u' v') :
    ∃ v < 5, mem W (r.getD u' 0) v ∧ τ.getD v 0 = v' := by
  simp only [mem, memB, row, img] at h
  rw [List.getD_eq_getElem _ _ (by simp [hu])] at h
  simp only [List.getElem_map, List.getElem_range] at h
  exact (testBit_colImg τ _ v').1 h

theorem sem_sym {k : ℕ} {T : St} {rem : List Fam} {s r τ : List ℕ} (h : symOK s r τ = true)
    (hS : Sem k (T.map (img r τ)) rem) : Sem k T rem := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hr, hs3⟩, hτ⟩ := h
  -- pushing a class forward
  let ps : ℕ → ℕ → ℕ := fun b α => s.getD α 0 % 3 ^ b
  let pt : ℕ → ℕ → ℕ := fun c β => τ.getD β 0 % 5 ^ c
  have push : ∀ (f : Fam) α β u v, u < 9 → v < 5 → inCls f α β u v →
      inCls f (ps f.1 α) (pt f.2 β) (s.getD u 0) (τ.getD v 0) := by
    rintro ⟨b, c⟩ α β u v hu hv ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [ps]
      rcases Nat.lt_or_ge b 2 with hb | hb
      · interval_cases b
        · simp only [pow_zero, Nat.mod_one]
        · simp only [pow_one] at h1 ⊢
          subst h1
          rw [hs3 u hu, hs3 (u % 3) (by omega), Nat.mod_mod]
      · have : u % 3 ^ b = u := Nat.mod_eq_of_lt (lt_of_lt_of_le hu
          (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb)))
        rw [this] at h1; subst h1; rfl
    · simp only [pt]
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc; simp only [pow_zero, Nat.mod_one]
      · have : v % 5 ^ c = v := Nat.mod_eq_of_lt (lt_of_lt_of_le hv
          (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)))
        rw [this] at h2; subst h2; rfl
  intro N lvl deep hc
  apply hS N (fun f => ((lvl f).1, ps f.1 (lvl f).2.1, pt f.2 (lvl f).2.2))
    (fun f t => ((deep f t).1, (deep f t).2.1, ps f.1 (deep f t).2.2.1, pt f.2 (deep f t).2.2.2))
  intro i u' v' n hu' hv' hm hn
  have hi : i < T.length := by simpa using lt_of_mem hm
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    ← List.getD_eq_getElem _ [] hi] at hm
  obtain ⟨v, hv, hmv, rfl⟩ := mem_img hu' hm
  obtain ⟨hru, hsr⟩ := hr u' hu'
  rcases hc i (r.getD u' 0) v n hru hv hmv hn with
    ⟨f, hf, h1, h2⟩ | ⟨f, hf, t, ht1, ht2, ht3, h4, h5, h6⟩
  · refine Or.inl ⟨f, hf, h1, ?_⟩
    have := push f _ _ _ _ hru hv h2
    rwa [hsr] at this
  · refine Or.inr ⟨f, hf, t, ht1, ht2, ht3, h4, h5, ?_⟩
    have := push f _ _ _ _ hru hv h6
    rwa [hsr] at this

/-! ### Branching -/

theorem testBit_cmask {f : Fam} {β v : ℕ} (hv : v < 5) :
    (cmask f β).testBit v = true ↔ v % 5 ^ f.2 = β := by
  unfold cmask
  rcases Nat.eq_zero_or_pos f.2 with hc | hc
  · simp only [hc, ite_true, pow_zero, Nat.mod_one]
    by_cases hb : β = 0
    · subst hb; simp only [ite_true, iff_true]; interval_cases v <;> decide
    · simp [hb, Ne.symm hb]
  · have h5 : v % 5 ^ f.2 = v := Nat.mod_eq_of_lt (lt_of_lt_of_le hv
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)))
    rw [h5, if_neg (by omega)]
    by_cases hb : β < 5
    · simp [hb, Nat.testBit_two_pow, eq_comm]
    · simp only [hb, ite_false, Nat.zero_testBit, Bool.false_eq_true, false_iff]; omega

theorem mem_rmPt {f : Fam} {α β : ℕ} {W : Pt} {u v : ℕ} (hu : u < 9) (hv : v < 5)
    (h : mem (rmPt f α β W) u v) : mem W u v ∧ ¬ inCls f α β u v := by
  simp only [mem, memB, row, rmPt] at h ⊢
  rw [List.getD_eq_getElem _ _ (by simp [hu])] at h
  simp only [List.getElem_map, List.getElem_range] at h
  split_ifs at h with h1
  · simp only [Nat.testBit_xor, Nat.testBit_land] at h
    by_cases hw : (W.getD u 0).testBit v = true
    · rw [hw, Bool.true_and] at h
      refine ⟨hw, fun ⟨_, h2⟩ => ?_⟩
      have := (testBit_cmask (f := f) (β := β) hv).2 h2
      rw [this] at h
      exact absurd h (by decide)
    · rw [Bool.not_eq_true] at hw
      rw [hw] at h
      simp at h
  · exact ⟨h, fun ⟨h2, _⟩ => h1 h2⟩

theorem getD_rmAt (T : St) (i j : ℕ) (f : Fam) (α β : ℕ) :
    (rmAt T i f α β).getD j [] = if j < T.length then
      (if j = i then rmPt f α β (T.getD j []) else T.getD j []) else [] := by
  unfold rmAt
  split_ifs with h1 h2
  · subst h2
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_mapIdx,
      List.getD_eq_getElem _ _ h1, if_pos rfl]
  · rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_mapIdx,
      List.getD_eq_getElem _ _ h1, if_neg h2]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem mem_rmAt {T : St} {i j : ℕ} {f : Fam} {α β u v : ℕ} (hu : u < 9) (hv : v < 5)
    (h : mem ((rmAt T i f α β).getD j []) u v) :
    mem (T.getD j []) u v ∧ ¬ (j = i ∧ inCls f α β u v) := by
  rw [getD_rmAt] at h
  split_ifs at h with h1 h2
  · subst h2
    exact ⟨(mem_rmPt hu hv h).1, fun ⟨_, h3⟩ => (mem_rmPt hu hv h).2 h3⟩
  · exact ⟨h, fun ⟨h3, _⟩ => h2 h3⟩
  · exact absurd h (mem_nil u v)

theorem meets_of_mem {f : Fam} {α β : ℕ} {W : Pt} {u v : ℕ} (hu : u < 9) (hv : v < 5)
    (hm : mem W u v) (hc : inCls f α β u v) : meets f α β W = true := by
  simp only [meets, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq]
  refine ⟨u, hu, hc.1, fun h0 => ?_⟩
  have h1 := congrArg (fun x => x.testBit v) h0
  simp only [Nat.testBit_land, Nat.zero_testBit] at h1
  have h2 := (testBit_cmask (f := f) (β := β) hv).2 hc.2
  simp only [mem, memB] at hm
  rw [hm, h2] at h1
  exact absurd h1 (by decide)

theorem firstOcc_of_min {T : St} {i : ℕ} (hi : i < T.length)
    (hmin : ∀ j < i, T.getD j [] ≠ T.getD i []) : firstOcc T i = true := by
  simp only [firstOcc, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  intro hmem
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hmem
  simp only [List.length_take] at hj
  rw [List.getElem_take] at hjx
  exact hmin j (by omega) (by rw [List.getD_eq_getElem _ _ (by omega), hjx])

theorem mem_kids {T : St} {f : Fam} {i α β : ℕ} (hi : i < T.length) (hf : firstOcc T i = true)
    (hα : α < 3 ^ f.1) (hβ : β < 5 ^ f.2) (hm : meets f α β (T.getD i []) = true) :
    rmAt T i f α β ∈ kids T f := by
  simp only [kids, List.mem_flatMap, List.mem_range]
  refine ⟨i, hi, ?_⟩
  simp only [hf, ite_true, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  simp only [List.getD_eq_getElem?_getD] at hm
  exact ⟨α, hα, β, hβ, by simp [hm]⟩

theorem mem_of_mem_kid {T C : St} {f : Fam} (hC : C ∈ kids T f) {j u v : ℕ} (hu : u < 9)
    (hv : v < 5) (h : mem (C.getD j []) u v) : mem (T.getD j []) u v := by
  simp only [kids, List.mem_flatMap, List.mem_range] at hC
  obtain ⟨i, _, hC⟩ := hC
  split_ifs at hC
  · simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hC
    obtain ⟨α, _, β, _, hC⟩ := hC
    split_ifs at hC
    · simp only [Option.some.injEq] at hC
      subst hC
      exact (mem_rmAt hu hv h).1
  · simp at hC

/-- Swapping two equal points. -/
def swp (i i' j : ℕ) : ℕ := if j = i then i' else if j = i' then i else j

theorem swp_swp (i i' j : ℕ) : swp i i' (swp i i' j) = j := by
  unfold swp; split_ifs <;> omega

theorem getD_swp {T : St} {i i' : ℕ} (h : T.getD i [] = T.getD i' []) (j : ℕ) :
    T.getD (swp i i' j) [] = T.getD j [] := by
  unfold swp; split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

theorem sem_branch {k : ℕ} {T : St} {f : Fam} {rem : List Fam} (hne : kids T f ≠ [])
    (hk : ∀ C ∈ kids T f, Sem k C rem) : Sem k T (f :: rem) := by
  intro N lvl deep hc
  -- the remaining families and the deep classes cover every cell outside the class of `f`
  have hrest : ∀ i u v n, u < 9 → v < 5 → mem (T.getD i []) u v → n < 2 ^ N →
      ¬ ((lvl f).1 = i ∧ inCls f (lvl f).2.1 (lvl f).2.2 u v) →
      (∃ g ∈ rem, (lvl g).1 = i ∧ inCls g (lvl g).2.1 (lvl g).2.2 u v) ∨
      (∃ g ∈ fams, ∃ t, 1 ≤ t ∧ t ≤ N ∧ i0 g ≤ k + t ∧ (deep g t).1 = i ∧
        n % 2 ^ t = (deep g t).2.1 ∧ inCls g (deep g t).2.2.1 (deep g t).2.2.2 u v) := by
    intro i u v n hu hv hm hn hno
    rcases hc i u v n hu hv hm hn with ⟨g, hg, h1, h2⟩ | h
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact absurd ⟨h1, h2⟩ hno
      · exact Or.inl ⟨g, hg, h1, h2⟩
    · exact Or.inr h
  set i := (lvl f).1
  set α := (lvl f).2.1
  set β := (lvl f).2.2
  by_cases hmeet : ∃ u < 9, ∃ v < 5, mem (T.getD i []) u v ∧ inCls f α β u v
  · obtain ⟨u0, hu0, v0, hv0, hm0, hc0⟩ := hmeet
    have hi := lt_of_mem hm0
    have hα : α < 3 ^ f.1 := hc0.1 ▸ Nat.mod_lt _ (by positivity)
    have hβ : β < 5 ^ f.2 := hc0.2 ▸ Nat.mod_lt _ (by positivity)
    -- the first occurrence of the point `T[i]`
    have hex : ∃ j, T.getD j [] = T.getD i [] := ⟨i, rfl⟩
    classical
    let i' := Nat.find hex
    have hi'eq : T.getD i' [] = T.getD i [] := Nat.find_spec hex
    have hi'le : i' ≤ i := Nat.find_min' hex rfl
    have hfirst : firstOcc T i' = true :=
      firstOcc_of_min (by omega) fun j hj => by
        rw [hi'eq]; exact Nat.find_min hex hj
    have hkid := mem_kids (by omega) hfirst hα hβ (by rw [hi'eq]; exact meets_of_mem hu0 hv0 hm0 hc0)
    apply hk _ hkid N (fun g => (swp i i' (lvl g).1, (lvl g).2))
      (fun g t => (swp i i' (deep g t).1, (deep g t).2))
    intro j u v n hu hv hm hn
    obtain ⟨hmT, hno⟩ := mem_rmAt hu hv hm
    have hmT' : mem (T.getD (swp i i' j) []) u v := by rwa [getD_swp hi'eq.symm]
    have hno' : ¬ (i = swp i i' j ∧ inCls f α β u v) := by
      rintro ⟨h1, h2⟩
      apply hno; refine ⟨?_, h2⟩
      have := congrArg (swp i i') h1
      rw [swp_swp] at this
      rw [← this]; unfold swp; simp
    rcases hrest (swp i i' j) u v n hu hv hmT' hn hno' with ⟨g, hg, h1, h2⟩ |
      ⟨g, hg, t, ht1, ht2, ht3, h4, h5, h6⟩
    · exact Or.inl ⟨g, hg, by simp [h1, swp_swp], h2⟩
    · exact Or.inr ⟨g, hg, t, ht1, ht2, ht3, by simp [h4, swp_swp], h5, h6⟩
  · -- the class of `f` meets nothing: any kid is covered by the rest
    obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil _ hne
    apply hk C hC N lvl deep
    intro j u v n hu hv hm hn
    have hmT := mem_of_mem_kid hC hu hv hm
    exact hrest j u v n hu hv hmT hn fun ⟨h1, h2⟩ =>
      hmeet ⟨u, hu, v, hv, by rw [h1]; exact hmT, h2⟩

/-! ### One level down -/

theorem getD_dbl (T : St) (j : ℕ) : (dbl T).getD j [] = T.getD (j / 2) [] := by
  induction T generalizing j with
  | nil => simp [dbl]
  | cons W T ih =>
    have e : dbl (W :: T) = W :: W :: dbl T := by simp [dbl]
    rw [e]
    match j with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      simp only [List.getD_cons_succ]
      rw [ih j, show (j + 2) / 2 = j / 2 + 1 by omega, List.getD_cons_succ]

theorem mod_two_pow_succ (b n t : ℕ) (hb : b < 2) :
    (b + 2 * n) % 2 ^ (t + 1) = b + 2 * (n % 2 ^ t) := by
  have hP : 0 < 2 ^ t := by positivity
  have e : b + 2 * n = (b + 2 * (n % 2 ^ t)) + 2 ^ (t + 1) * (n / 2 ^ t) := by
    rw [pow_succ]; have := Nat.div_add_mod n (2 ^ t); nlinarith
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [pow_succ]; have := Nat.mod_lt n hP; omega

theorem sem_next {k : ℕ} {T : St} (h : Sem (k + 1) (dbl T) (famsAt (k + 1))) : Sem k T [] := by
  intro N lvl deep hc
  rcases N with _ | N
  · apply h 0 lvl deep
    intro j u v n hu hv hm _
    rw [getD_dbl] at hm
    rcases hc (j / 2) u v 0 hu hv hm (by norm_num) with ⟨f, hf, _⟩ | ⟨f, _, t, ht1, ht2, _⟩
    · simp at hf
    · omega
  · apply h N (fun f => (2 * (deep f 1).1 + (deep f 1).2.1, (deep f 1).2.2))
      (fun f t => (2 * (deep f (t + 1)).1 + (deep f (t + 1)).2.1 % 2, (deep f (t + 1)).2.1 / 2,
        (deep f (t + 1)).2.2))
    intro j u v n' hu hv hm hn'
    rw [getD_dbl] at hm
    have hn : j % 2 + 2 * n' < 2 ^ (N + 1) := by rw [pow_succ]; omega
    rcases hc (j / 2) u v (j % 2 + 2 * n') hu hv hm hn with ⟨f, hf, _⟩ |
      ⟨f, hf, t, ht1, ht2, ht3, h4, h5, h6⟩
    · simp at hf
    · rcases Nat.lt_or_ge t 2 with ht | ht
      · obtain rfl : t = 1 := by omega
        refine Or.inl ⟨f, ?_, ?_, h6⟩
        · simp only [famsAt, List.mem_filter, decide_eq_true_eq]; exact ⟨hf, by omega⟩
        · simp only
          rw [h4, ← h5]; omega
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [mod_two_pow_succ _ _ _ (Nat.mod_lt _ (by norm_num))] at h5
        refine Or.inr ⟨f, hf, t', by omega, by omega, by omega, ?_, ?_, h6⟩
        · simp only; rw [h4, ← h5]; omega
        · simp only; rw [← h5]; omega

/-! ### Leaves: the weighted union bound -/

theorem list_sum_range (n : ℕ) (F : ℕ → ℕ) : ((List.range n).map F).sum = ∑ x ∈ range n, F x := by
  rw [Finset.sum_eq_multiset_sum]; rfl

/-- Summing over one residue class mod `m`. -/
theorem sum_range_mod (m q α : ℕ) (hα : α < m) (F : ℕ → ℕ) :
    ∑ j ∈ range q, F (α + m * j) = ∑ x ∈ range (m * q), if x % m = α then F x else 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, mul_add, mul_one, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_eq_single α]
    · rw [if_pos (by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hα]),
        Nat.add_comm]
    · intro x hx hne
      rw [if_neg]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
      exact hne
    · intro h; exact absurd (Finset.mem_range.2 hα) h

theorem zw_eq_zero_of_not_mem {T : St} {ys : List (List ℕ)} {i u v : ℕ}
    (h : ¬ mem (T.getD i []) u v) : zw T ys i u v = 0 := by
  unfold zw; simp only [mem] at h; rw [if_neg h]

theorem mem_of_zw_ne_zero {T : St} {ys : List (List ℕ)} {i u v : ℕ} (h : zw T ys i u v ≠ 0) :
    mem (T.getD i []) u v := by
  by_contra h'; exact h (zw_eq_zero_of_not_mem h')

theorem fams_cases {f : Fam} (hf : f ∈ fams) :
    f = (0, 0) ∨ f = (1, 0) ∨ f = (2, 0) ∨ f = (0, 1) ∨ f = (1, 1) ∨ f = (2, 1) := by
  simpa [fams] using hf

/-- `clsW` is the class sum. -/
theorem clsW_eq {T : St} {ys : List (List ℕ)} {i : ℕ} {f : Fam} (hf : f ∈ fams) {α β : ℕ}
    (hα : α < 3 ^ f.1) (hβ : β < 5 ^ f.2) :
    clsW T ys i f α β = ∑ u ∈ range 9, ∑ v ∈ range 5,
      if inCls f α β u v then zw T ys i u v else 0 := by
  have h9 : 3 ^ f.1 * (9 / 3 ^ f.1) = 9 := by
    rcases fams_cases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h5 : 5 ^ f.2 * (5 / 5 ^ f.2) = 5 := by
    rcases fams_cases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  unfold clsW
  simp only [list_sum_range]
  rw [Finset.sum_congr rfl fun j _ => sum_range_mod _ _ _ hβ
    (fun v => zw T ys i (α + 3 ^ f.1 * j) v), h5]
  rw [sum_range_mod _ _ _ hα (fun u => ∑ x ∈ range 5, if x % 5 ^ f.2 = β then zw T ys i u x else 0),
    h9]
  apply Finset.sum_congr rfl; intro u _
  by_cases hu : u % 3 ^ f.1 = α
  · simp only [hu, if_true]
    apply Finset.sum_congr rfl; intro v _
    simp [inCls, hu]
  · simp only [hu, if_false]
    symm; apply Finset.sum_eq_zero; intro v _
    simp [inCls, hu]

theorem le_foldr_max {L : List ℕ} {x : ℕ} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- Every class sum of family `f` is at most `sMax f`. -/
theorem cls_le {T : St} {ys : List (List ℕ)} {f : Fam} (hf : f ∈ fams) (i α β : ℕ) :
    ∑ u ∈ range 9, ∑ v ∈ range 5, (if inCls f α β u v then zw T ys i u v else 0) ≤
      sMax T ys f := by
  by_cases hi : i < T.length
  · by_cases hα : α < 3 ^ f.1
    · by_cases hβ : β < 5 ^ f.2
      · rw [← clsW_eq hf hα hβ]
        apply le_foldr_max
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨i, hi, α, hα, β, hβ, rfl⟩
      · rw [Finset.sum_eq_zero]; · exact Nat.zero_le _
        intro u _; apply Finset.sum_eq_zero; intro v _
        rw [if_neg]; rintro ⟨_, h2⟩; exact hβ (h2 ▸ Nat.mod_lt _ (by positivity))
    · rw [Finset.sum_eq_zero]; · exact Nat.zero_le _
      intro u _; apply Finset.sum_eq_zero; intro v _
      rw [if_neg]; rintro ⟨h1, _⟩; exact hα (h1 ▸ Nat.mod_lt _ (by positivity))
  · rw [Finset.sum_eq_zero]; · exact Nat.zero_le _
    intro u _; apply Finset.sum_eq_zero; intro v _
    split_ifs
    · exact zw_eq_zero_of_not_mem fun h => hi (lt_of_mem h)
    · rfl

theorem card_mod_le (N t m : ℕ) (ht : t ≤ N) :
    ((range (2 ^ N)).filter fun n => n % 2 ^ t = m).card ≤ 2 ^ (N - t) := by
  calc _ ≤ (range (2 ^ (N - t))).card := ?_
    _ = 2 ^ (N - t) := card_range _
  refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ t) ?_ ?_
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hn
    simp only [coe_range, Set.mem_Iio]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' ht]; exact hn.1
  · intro n hn n' hn' heq
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hn hn'
    simp only at heq
    rw [← Nat.div_add_mod n (2 ^ t), ← Nat.div_add_mod n' (2 ^ t), heq, hn.2, hn'.2]

/-- The weight of one class: depth `t ≤ N` below point `i₀`. -/
theorem class_weight {T : St} {ys : List (List ℕ)} {f : Fam} (hf : f ∈ fams) {N t : ℕ}
    (ht : t ≤ N) (i₀ m α β : ℕ) :
    ∑ i ∈ range T.length, ∑ n ∈ range (2 ^ N), ∑ u ∈ range 9, ∑ v ∈ range 5,
      (if i = i₀ ∧ n % 2 ^ t = m ∧ inCls f α β u v then zw T ys i u v else 0) ≤
      2 ^ (N - t) * sMax T ys f := by
  classical
  set X : ℕ → ℕ := fun i => ∑ u ∈ range 9, ∑ v ∈ range 5,
    (if inCls f α β u v then zw T ys i u v else 0)
  have e1 : ∀ i n, (∑ u ∈ range 9, ∑ v ∈ range 5,
      (if i = i₀ ∧ n % 2 ^ t = m ∧ inCls f α β u v then zw T ys i u v else 0)) =
      if i = i₀ then (if n % 2 ^ t = m then X i else 0) else 0 := by
    intro i n
    by_cases h1 : i = i₀ <;> by_cases h2 : n % 2 ^ t = m <;> simp [h1, h2, X]
  simp only [e1]
  calc _ = ∑ i ∈ range T.length, if i = i₀ then
        ((range (2 ^ N)).filter fun n => n % 2 ^ t = m).card * X i else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases h1 : i = i₀
        · simp only [h1, if_true]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        · simp [h1]
    _ ≤ ((range (2 ^ N)).filter fun n => n % 2 ^ t = m).card * X i₀ := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp
    _ ≤ 2 ^ (N - t) * sMax T ys f :=
        Nat.mul_le_mul (card_mod_le N t m ht) (cls_le hf i₀ α β)

/-- The geometric tail is strictly short. -/
theorem geom_tail (t0 : ℕ) (h1 : 1 ≤ t0) (h3 : t0 ≤ 3) (N : ℕ) :
    4 * (∑ t ∈ range (N + 1), if t0 ≤ t then 2 ^ (N - t) else 0) + 1 ≤ 2 ^ N * 2 ^ (3 - t0) := by
  have key : ∀ N, (t0 ≤ N + 1 → (∑ t ∈ range (N + 1), if t0 ≤ t then 2 ^ (N - t) else 0) + 1 =
      2 ^ (N + 1 - t0)) ∧ (N + 1 < t0 → (∑ t ∈ range (N + 1), if t0 ≤ t then 2 ^ (N - t) else 0) = 0) := by
    intro N
    induction N with
    | zero =>
      constructor
      · intro h; obtain rfl : t0 = 1 := by omega
        simp
      · intro h; simp; omega
    | succ N ih =>
      have e : (∑ t ∈ range (N + 1 + 1), if t0 ≤ t then 2 ^ (N + 1 - t) else 0) =
          2 * (∑ t ∈ range (N + 1), if t0 ≤ t then 2 ^ (N - t) else 0) +
            (if t0 ≤ N + 1 then 1 else 0) := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro t ht
          have := Finset.mem_range.1 ht
          split_ifs
          · rw [show N + 1 - t = (N - t) + 1 by omega, pow_succ]; ring
          · rfl
        · simp
      rw [e]
      constructor
      · intro h
        by_cases h' : t0 ≤ N + 1
        · rw [if_pos h']
          have := ih.1 h'
          rw [show N + 1 + 1 - t0 = (N + 1 - t0) + 1 by omega, pow_succ]; omega
        · obtain rfl : t0 = N + 2 := by omega
          rw [ih.2 (by omega), if_neg h']; simp
      · intro h
        rw [ih.2 (by omega), if_neg (by omega)]
  have e3 : 2 ^ N * 2 ^ (3 - t0) = 2 ^ (N + 1 - t0) * 4 ∨ N + 1 < t0 := by
    by_cases h : t0 ≤ N + 1
    · left; rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    · right; omega
  by_cases h : t0 ≤ N + 1
  · have := (key N).1 h
    rcases e3 with e3 | e3
    · rw [e3]; omega
    · omega
  · rw [(key N).2 (by omega)]
    have : 0 < 2 ^ N * 2 ^ (3 - t0) := by positivity
    omega

theorem i0_le_three (f : Fam) : i0 f ≤ 3 := by unfold i0; split_ifs <;> omega

/-- **Leaf soundness: the weighted union bound.** -/
theorem sem_leaf {k : ℕ} {T : St} {rem : List Fam} {ys : List (List ℕ)}
    (h : leafOK k T rem ys = true) : Sem k T rem := by
  classical
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨hrem, hpos⟩, hcap⟩ := h
  intro N lvl deep hc
  set Z := zw T ys
  set F6 := fams.toFinset
  have hF6 : ∀ f, f ∈ F6 ↔ f ∈ fams := fun f => List.mem_toFinset
  have htot : tot T ys = ∑ i ∈ range T.length, ∑ u ∈ range 9, ∑ v ∈ range 5, Z i u v := by
    unfold tot; simp only [list_sum_range]; rfl
  -- the class terms
  let A : Fam → ℕ → ℕ → ℕ → ℕ → ℕ := fun f i n u v =>
    if f ∈ rem then (if i = (lvl f).1 ∧ n % 2 ^ 0 = 0 ∧ inCls f (lvl f).2.1 (lvl f).2.2 u v
      then Z i u v else 0) else 0
  let B : Fam → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun f t i n u v =>
    if 1 ≤ t ∧ i0 f ≤ k + t then (if i = (deep f t).1 ∧ n % 2 ^ t = (deep f t).2.1 ∧
      inCls f (deep f t).2.2.1 (deep f t).2.2.2 u v then Z i u v else 0) else 0
  have hleaf : ∀ i n u v, n < 2 ^ N → u < 9 → v < 5 →
      Z i u v ≤ ∑ f ∈ F6, (A f i n u v + ∑ t ∈ range (N + 1), B f t i n u v) := by
    intro i n u v hn hu hv
    by_cases hz : Z i u v = 0
    · rw [hz]; exact Nat.zero_le _
    have hm := mem_of_zw_ne_zero hz
    rcases hc i u v n hu hv hm hn with ⟨f, hf, h1, h2⟩ | ⟨f, hf, t, ht1, ht2, ht3, h4, h5, h6⟩
    · have hfF : f ∈ F6 := (hF6 f).2 (hrem f hf)
      calc Z i u v = A f i n u v := by
            simp only [A, if_pos hf]; rw [if_pos ⟨h1.symm, by rw [pow_zero, Nat.mod_one], h2⟩]
        _ ≤ A f i n u v + ∑ t ∈ range (N + 1), B f t i n u v := Nat.le_add_right _ _
        _ ≤ _ := Finset.single_le_sum (f := fun f => A f i n u v + ∑ t ∈ range (N + 1), B f t i n u v)
            (fun _ _ => Nat.zero_le _) hfF
    · have hfF : f ∈ F6 := (hF6 f).2 hf
      calc Z i u v = B f t i n u v := by
            simp only [B, if_pos (And.intro ht1 ht3)]; rw [if_pos ⟨h4.symm, h5, h6⟩]
        _ ≤ ∑ t ∈ range (N + 1), B f t i n u v :=
            Finset.single_le_sum (f := fun t => B f t i n u v) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 (by omega))
        _ ≤ A f i n u v + ∑ t ∈ range (N + 1), B f t i n u v := Nat.le_add_left _ _
        _ ≤ _ := Finset.single_le_sum (f := fun f => A f i n u v + ∑ t ∈ range (N + 1), B f t i n u v)
            (fun _ _ => Nat.zero_le _) hfF
  -- per-family bounds
  set G : Fam → ℕ := fun f => ∑ t ∈ range (N + 1), if 1 ≤ t ∧ i0 f ≤ k + t then 2 ^ (N - t) else 0
  have hA : ∀ f ∈ F6, ∑ i ∈ range T.length, ∑ n ∈ range (2 ^ N), ∑ u ∈ range 9, ∑ v ∈ range 5,
      A f i n u v ≤ (if f ∈ rem then 2 ^ N else 0) * sMax T ys f := by
    intro f hf
    by_cases hr : f ∈ rem
    · simp only [A, if_pos hr]
      have := class_weight (T := T) (ys := ys) ((hF6 f).1 hf) (Nat.zero_le N) (lvl f).1 0
        (lvl f).2.1 (lvl f).2.2
      simpa using this
    · simp [A, hr]
  have hB : ∀ f ∈ F6, ∀ t ∈ range (N + 1), ∑ i ∈ range T.length, ∑ n ∈ range (2 ^ N),
      ∑ u ∈ range 9, ∑ v ∈ range 5, B f t i n u v ≤
        (if 1 ≤ t ∧ i0 f ≤ k + t then 2 ^ (N - t) else 0) * sMax T ys f := by
    intro f hf t ht
    by_cases hc' : 1 ≤ t ∧ i0 f ≤ k + t
    · simp only [B, if_pos hc']
      exact class_weight ((hF6 f).1 hf) (by have := Finset.mem_range.1 ht; omega) _ _ _ _
    · simp [B, hc']
  -- assemble
  have hmain : 2 ^ N * tot T ys ≤ ∑ f ∈ F6, ((if f ∈ rem then 2 ^ N else 0) + G f) * sMax T ys f := by
    rw [htot, Finset.mul_sum]
    calc ∑ i ∈ range T.length, 2 ^ N * ∑ u ∈ range 9, ∑ v ∈ range 5, Z i u v
        = ∑ i ∈ range T.length, ∑ n ∈ range (2 ^ N), ∑ u ∈ range 9, ∑ v ∈ range 5, Z i u v := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_const, card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ range T.length, ∑ n ∈ range (2 ^ N), ∑ u ∈ range 9, ∑ v ∈ range 5,
            ∑ f ∈ F6, (A f i n u v + ∑ t ∈ range (N + 1), B f t i n u v) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro n hn
          apply Finset.sum_le_sum; intro u hu; apply Finset.sum_le_sum; intro v hv
          exact hleaf i n u v (Finset.mem_range.1 hn) (Finset.mem_range.1 hu) (Finset.mem_range.1 hv)
      _ = ∑ f ∈ F6, ((∑ i ∈ range T.length, ∑ n ∈ range (2 ^ N), ∑ u ∈ range 9, ∑ v ∈ range 5,
            A f i n u v) + ∑ t ∈ range (N + 1), ∑ i ∈ range T.length, ∑ n ∈ range (2 ^ N),
              ∑ u ∈ range 9, ∑ v ∈ range 5, B f t i n u v) := by
          simp_rw [Finset.sum_comm (s := range 5) (t := F6), Finset.sum_comm (s := range 9) (t := F6),
            Finset.sum_comm (s := range (2 ^ N)) (t := F6),
            Finset.sum_comm (s := range T.length) (t := F6), Finset.sum_add_distrib,
            Finset.sum_comm (s := range 5) (t := range (N + 1)),
            Finset.sum_comm (s := range 9) (t := range (N + 1)),
            Finset.sum_comm (s := range (2 ^ N)) (t := range (N + 1)),
            Finset.sum_comm (s := range T.length) (t := range (N + 1))]
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro f hf
          rw [add_mul, Finset.sum_mul]
          apply Nat.add_le_add (hA f hf)
          apply Finset.sum_le_sum; intro t ht
          exact hB f hf t ht
  -- the cap inequality
  have hcap' : ∑ f ∈ F6, sMax T ys f * cap4 k rem f ≤ 4 * tot T ys := by
    rw [List.sum_toFinset _ (by decide : fams.Nodup)]; exact hcap
  have hper : ∀ f ∈ F6, 4 * ((if f ∈ rem then 2 ^ N else 0) + G f) + 1 ≤ 2 ^ N * cap4 k rem f := by
    intro f _
    have hg := geom_tail (max 1 (i0 f - k)) (le_max_left _ _)
      (max_le (by norm_num) (by have := i0_le_three f; omega)) N
    have eG : G f = ∑ t ∈ range (N + 1), if max 1 (i0 f - k) ≤ t then 2 ^ (N - t) else 0 := by
      apply Finset.sum_congr rfl; intro t _
      congr 1; apply propext; constructor
      · rintro ⟨h1, h2⟩; exact max_le h1 (by omega)
      · intro h; exact ⟨le_trans (le_max_left _ _) h, by have := le_trans (le_max_right _ _) h; omega⟩
    unfold cap4
    rw [eG]
    simp only [List.contains_iff_mem]
    split_ifs <;> nlinarith
  have hsum : 4 * (2 ^ N * tot T ys) + ∑ f ∈ F6, sMax T ys f ≤ 2 ^ N * (4 * tot T ys) := by
    calc 4 * (2 ^ N * tot T ys) + ∑ f ∈ F6, sMax T ys f
        ≤ 4 * (∑ f ∈ F6, ((if f ∈ rem then 2 ^ N else 0) + G f) * sMax T ys f) +
            ∑ f ∈ F6, sMax T ys f := by omega
      _ = ∑ f ∈ F6, (4 * ((if f ∈ rem then 2 ^ N else 0) + G f) + 1) * sMax T ys f := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro f _; ring
      _ ≤ ∑ f ∈ F6, 2 ^ N * (sMax T ys f * cap4 k rem f) := by
          apply Finset.sum_le_sum; intro f hf
          have := hper f hf
          calc _ ≤ (2 ^ N * cap4 k rem f) * sMax T ys f := Nat.mul_le_mul_right _ this
            _ = _ := by ring
      _ = 2 ^ N * ∑ f ∈ F6, sMax T ys f * cap4 k rem f := by rw [Finset.mul_sum]
      _ ≤ 2 ^ N * (4 * tot T ys) := Nat.mul_le_mul_left _ hcap'
  have hs0 : sMax T ys (0, 0) = 0 := by
    have e : 2 ^ N * (4 * tot T ys) = 4 * (2 ^ N * tot T ys) := by ring
    have h1 : ∑ f ∈ F6, sMax T ys f ≤ 0 := by omega
    have h2 : sMax T ys (0, 0) ≤ ∑ f ∈ F6, sMax T ys f :=
      Finset.single_le_sum (f := fun f => sMax T ys f) (fun _ _ => Nat.zero_le _)
        ((hF6 _).2 (by simp [fams]))
    omega
  -- but some point carries weight
  rw [htot] at hpos
  obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hpos)
  have := cls_le (T := T) (ys := ys) (f := (0, 0)) (by simp [fams]) i 0 0
  have e : ∀ u v, inCls (0, 0) 0 0 u v := fun u v =>
    ⟨by show u % 3 ^ 0 = 0; rw [pow_zero, Nat.mod_one], by show v % 5 ^ 0 = 0; rw [pow_zero, Nat.mod_one]⟩
  simp only [e, if_true] at this
  rw [hs0] at this
  exact hi' (Nat.le_zero.1 this)

/-! ### Entries -/

/-- All references hold. -/
def AllSem : List Ref → Prop
  | [] => True
  | (k, rem, E) :: l => Sem k E rem ∧ AllSem l

theorem allSem_nil : AllSem [] := trivial

theorem allSem_cons {k : ℕ} {rem : List Fam} {E : St} {l : List Ref} (h : Sem k E rem)
    (t : AllSem l) : AllSem ((k, rem, E) :: l) := ⟨h, t⟩

theorem allSem_get {refs : List Ref} (h : AllSem refs) {p : ℕ} (hp : p < refs.length) :
    Sem (refs.getD p (0, [], [])).1 (refs.getD p (0, [], [])).2.2 (refs.getD p (0, [], [])).2.1 := by
  induction refs generalizing p with
  | nil => simp at hp
  | cons a l ih =>
    obtain ⟨k, rem, E⟩ := a
    obtain ⟨h1, h2⟩ := h
    rcases p with _ | p
    · simpa using h1
    · simpa using ih h2 (by simpa using hp)

theorem sem_of_justOK {refs : List Ref} (hrefs : AllSem refs) {k : ℕ} {rem : List Fam} {C : St}
    {j : Just} (h : justOK refs k rem C j = true) : Sem k C rem := by
  obtain ⟨p, s, r, τ, g⟩ := j
  unfold justOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, h⟩ := h
  have hS := allSem_get hrefs hp
  generalize refs.getD p (0, [], []) = R at h hS
  obtain ⟨k', rem', E⟩ := R
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, hsym⟩, hemb⟩ := h
  exact sem_sym hsym (sem_embed hemb hS)

theorem exists_zip_of_mem {l : List St} {m : List Just} (hlen : l.length = m.length) {x : St}
    (hx : x ∈ l) : ∃ y, (x, y) ∈ l.zip m := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  refine ⟨m[p]'(hlen ▸ hp), ?_⟩
  have : (l.zip m)[p]'(by rw [List.length_zip]; omega) = (l[p], m[p]'(hlen ▸ hp)) :=
    List.getElem_zip
  rw [← this]; exact List.getElem_mem _

/-- **Soundness of one certificate entry.** -/
theorem sem_of_entryOK (refs : List Ref) (hrefs : AllSem refs) (k : ℕ) (rem : List Fam) (T : St)
    (c : ECert) (h : entryOK refs k rem T c = true) : Sem k T rem := by
  cases c with
  | leaf ys => exact sem_leaf h
  | br js =>
    cases rem with
    | nil => exact absurd h (by simp [entryOK])
    | cons f rem' =>
      change (0 < js.length && (kids T f).length == js.length &&
        ((kids T f).zip js).all fun p => justOK refs k rem' p.1 p.2) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hpos, hlen⟩, hall⟩ := h
      refine sem_branch (List.ne_nil_of_length_pos (hlen ▸ hpos)) fun C hC => ?_
      obtain ⟨j, hj⟩ := exists_zip_of_mem hlen hC
      have := hall (C, j) hj
      exact sem_of_justOK hrefs this
  | nx j =>
    change (rem.isEmpty && justOK refs (k + 1) (famsAt (k + 1)) (dbl T) j) = true at h
    rw [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, hj⟩ := h
    exact sem_next (sem_of_justOK hrefs hj)

end LeanFormalizations.CoveringSmooth235.P2Game
