/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# The HJSW pinwheel: the `3(p−1)` no-three-in-line construction (half-band form)

Hall–Jackson–Sudbery–Wild (J. Combin. Theory Ser. A 18 (1975) 336–341, Theorem 2) realize
`3(p−1)` no-three-in-line points in the `2p × 2p` grid — density `3/2`, the best *proven* constant.

## ⚠️ Why the construction is the *half-band* one (and not the naïve `{0,p}²` corners)

An earlier attempt kept three of the four `{0,p}²`-translates `(a,b),(a+p,b),(a,b+p),(a+p,b+p)` of
each residue class, dropping one corner. **That set is no-three-in-line for NO drop rule** (brute-forced
INFEASIBLE at `p = 7` for every `k`): the symmetric corner layout couples each class to a slope-`+1`
partner *and* a slope-`−1` partner at once, forcing both diagonals of the class to be broken — which a
single drop cannot do. The genuine HJSW construction breaks this symmetry with a **half-band shift**.

For each nonzero residue `a ∈ [1,p)` put `b = (k·a⁻¹) mod p ∈ [1,p)`. With `h = (p−1)/2`:
* the **outer** column sits at `x = a + h`;
* the **inner** column sits at `x = a + h + p` when `a ≤ h` (left half) or `x = a + h − p` when `a > h`
  (right half) — i.e. the `±p` translate always points *toward the centre*;
* the rows are `y = b` and `y = b + p`.
The kept three points are the **whole inner column** `(inner, b), (inner, b+p)` plus the **outer corner
on `b`'s own side** — `(outer, b+p)` if `b` is in the upper half (`h < b`), else `(outer, b)`. (The
global `+h` shift in `x` lands the figure in `[0,2p)²`; it is a single translation, so it preserves
every collinearity.) This is HJSW Figure I read class-by-class instead of family-by-family.

## The proof of no-three-in-line (`pinwheel_noThree`, fully machine-checked, axiom-clean)
`pinwheel_card = 3(p−1)` and `pinwheel_grid ⊆ [0,2p)²` are mechanical. The no-three argument:
* every kept point lies on the sheared hyperbola `(x − h)·y ≡ k` (`pinKeep_rel`); the general HJSW
  Lemma then gives, for any collinear triple, two points of one residue class
  (`pinwheel_collinear_same_xres`, via the `det3` collapse sheared by `−h`);
* slope `0`/`∞` are automatically safe — each row/column meets a single class (`pinwheel_eq_*`);
* the **same-class** subcase is impossible — the three kept points of a class form a right triangle of
  area `p²/2` (`pinKeep_not_collinear`);
* the surviving danger is the **cross-class slope-`±1`** incidence: the two classes on such a line are
  σ-reflections (`hyperbola_slope_one_reflection` / `_neg_one_reflection`), and HJSW's family layout
  puts the partner's three points on lines offset by exactly `±p` from the diagonal, so none is on it.
-/
import LeanFormalizations.Combinatorics.NoThreeInLine.HyperbolaLine
import LeanFormalizations.Combinatorics.NoThreeInLine.UpperBound

namespace LeanFormalizations.NoThreeInLine

open Finset

/-! ### The half-width `h = (p−1)/2` and the column abscissae -/

/-- Half-width `h = (p−1)/2`. For odd `p`, `2h + 1 = p`. -/
def pinH (p : ℕ) : ℕ := (p - 1) / 2

/-- For odd `p`, `2·((p−1)/2) + 1 = p`. -/
theorem two_mul_pinH_add_one {p : ℕ} (hp : Odd p) : 2 * pinH p + 1 = p := by
  obtain ⟨m, rfl⟩ := hp; unfold pinH; omega

/-- The outer-column abscissa of class `a` (shifted into `[0,2p)`): `a + h`. -/
def pinOuterX (p a : ℕ) : ℕ := a + pinH p

/-- The inner-column abscissa: `a + h + p` if `a ≤ h` (left half), else `a + h − p` (right half). -/
def pinInnerX (p a : ℕ) : ℕ := if a ≤ pinH p then a + pinH p + p else a + pinH p - p

theorem pinOuterX_cast {p a : ℕ} :
    (pinOuterX p a : ZMod p) = (a : ZMod p) + (pinH p : ZMod p) := by
  unfold pinOuterX; push_cast; ring

theorem pinInnerX_cast {p a : ℕ} (hp : Odd p) (_ha : a < p) :
    (pinInnerX p a : ZMod p) = (a : ZMod p) + (pinH p : ZMod p) := by
  have h2 := two_mul_pinH_add_one hp
  unfold pinInnerX
  split
  · push_cast [ZMod.natCast_self]; ring
  · rename_i hr
    rw [Nat.cast_sub (by omega : p ≤ a + pinH p)]
    push_cast [ZMod.natCast_self]; ring

theorem pinOuterX_lt {p a : ℕ} (hp : Odd p) (ha : a < p) : pinOuterX p a < 2 * p := by
  have h2 := two_mul_pinH_add_one hp; unfold pinOuterX; omega

theorem pinInnerX_lt {p a : ℕ} (hp : Odd p) (ha : a < p) : pinInnerX p a < 2 * p := by
  have h2 := two_mul_pinH_add_one hp; unfold pinInnerX; split <;> omega

/-- The two columns of a class are distinct (they differ by `p`). -/
theorem pinOuterX_ne_pinInnerX {p a : ℕ} (hp : Odd p) : pinOuterX p a ≠ pinInnerX p a := by
  have h2 := two_mul_pinH_add_one hp; unfold pinOuterX pinInnerX; split <;> omega

/-! ### The kept point set of a class, the pinwheel, count and grid -/

/-- The three kept points of residue class `a` (`b = hyperbolaY p k a`): the whole inner column,
plus the outer corner on `b`'s own half-band. -/
def pinKeep (p k a : ℕ) : Finset (ℕ × ℕ) :=
  {(pinInnerX p a, hyperbolaY p k a), (pinInnerX p a, hyperbolaY p k a + p),
    (pinOuterX p a, if pinH p < hyperbolaY p k a then hyperbolaY p k a + p else hyperbolaY p k a)}

/-- **The HJSW pinwheel point set**: three points of each nonzero residue class. -/
def pinwheel (p k : ℕ) : Finset (ℕ × ℕ) := (Finset.Ico 1 p).biUnion (pinKeep p k)

private theorem res_ne_zero {p r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < p) : (r : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd; have := Nat.le_of_dvd hr1 hd; omega

/-- Each kept set has exactly three points. -/
theorem pinKeep_card {p k a : ℕ} (hp : Odd p) : (pinKeep p k a).card = 3 := by
  have hco := pinOuterX_ne_pinInnerX (p := p) (a := a) hp
  have h2 := two_mul_pinH_add_one hp
  unfold pinKeep
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        refine ⟨fun h => ?_, fun h => hco h.1.symm⟩
        omega),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        exact fun h => hco h.1.symm),
      Finset.card_singleton]

/-- The `x`-residue of any kept point of class `a` is `a + h`. -/
theorem pinKeep_xres {p k a : ℕ} (hp : Odd p) (ha : a < p) {x : ℕ × ℕ}
    (hx : x ∈ pinKeep p k a) : (x.1 : ZMod p) = (a : ZMod p) + (pinH p : ZMod p) := by
  unfold pinKeep at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact pinInnerX_cast hp ha
  · exact pinInnerX_cast hp ha
  · exact pinOuterX_cast

/-- The `y`-residue of any kept point of class `a` is `b = hyperbolaY p k a`. -/
theorem pinKeep_yres {p k a : ℕ} {x : ℕ × ℕ} (hx : x ∈ pinKeep p k a) :
    (x.2 : ZMod p) = (hyperbolaY p k a : ZMod p) := by
  unfold pinKeep at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rfl
  · push_cast [ZMod.natCast_self]; ring
  · split <;> push_cast [ZMod.natCast_self] <;> ring

/-- Distinct residues give disjoint kept sets (the `x`-residue `a + h` determines `a`). -/
theorem pinKeep_disjoint {p k : ℕ} (hp : Odd p) {a b : ℕ}
    (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    Disjoint (pinKeep p k a) (pinKeep p k b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have e1 := pinKeep_xres hp ha hxa
  have e2 := pinKeep_xres hp hb hxb
  have he : (a : ZMod p) = (b : ZMod p) := add_right_cancel (e1.symm.trans e2)
  have : a % p = b % p := (ZMod.natCast_eq_natCast_iff' a b p).mp he
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- **The pinwheel has `3(p−1)` points.** Three kept points per class, `p−1` disjoint classes. -/
theorem pinwheel_card {p k : ℕ} (hp : Odd p) (_hp1 : 0 < p) :
    (pinwheel p k).card = 3 * (p - 1) := by
  unfold pinwheel
  rw [Finset.card_biUnion (fun a ha b hb hab =>
        pinKeep_disjoint hp (Finset.mem_Ico.mp ha).2 (Finset.mem_Ico.mp hb).2 hab)]
  rw [Finset.sum_congr rfl (fun a _ => pinKeep_card hp)]
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega

/-- **The pinwheel lies in the `2p × 2p` grid.** -/
theorem pinwheel_grid {p k : ℕ} (hp : Odd p) (hp1 : 0 < p) :
    IsGridSet (2 * p) (pinwheel p k) := by
  haveI : NeZero p := ⟨hp1.ne'⟩
  intro x hx
  unfold pinwheel at hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  rw [Finset.mem_Ico] at ha
  have hya : hyperbolaY p k a < p := ZMod.val_lt _
  have hox := pinOuterX_lt hp ha.2
  have hix := pinInnerX_lt hp ha.2
  unfold pinKeep at hxa
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
  rcases hxa with rfl | rfl | rfl
  · exact ⟨hix, by omega⟩
  · exact ⟨hix, by omega⟩
  · exact ⟨hox, by split <;> omega⟩

/-! ### Membership + hyperbola-relation plumbing -/

/-- A pinwheel point is a kept point of some nonzero residue class. -/
theorem mem_pinwheel {p k : ℕ} {x : ℕ × ℕ} (hx : x ∈ pinwheel p k) :
    ∃ a, 1 ≤ a ∧ a < p ∧ x ∈ pinKeep p k a := by
  unfold pinwheel at hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  rw [Finset.mem_Ico] at ha
  exact ⟨a, ha.1, ha.2, hxa⟩

/-- Every kept point lies on the **sheared** hyperbola `(x − h)·y ≡ k (mod p)`. (Unshifting the
`+h` translate recovers the original residue `a`, and `a·b ≡ k`.) -/
theorem pinKeep_rel {p k a : ℕ} [Fact p.Prime] (hp : Odd p) (ha1 : 1 ≤ a) (ha2 : a < p)
    {x : ℕ × ℕ} (hx : x ∈ pinKeep p k a) :
    ((x.1 : ZMod p) - (pinH p : ZMod p)) * (x.2 : ZMod p) = (k : ZMod p) := by
  rw [pinKeep_xres hp ha2 hx, pinKeep_yres hx, add_sub_cancel_right]
  exact hyperbola_xy_eq (res_ne_zero ha1 ha2)

/-- **The sheared HJSW collapse.** Three points on the sheared hyperbola `(x − h)·y ≡ k`, collinear
over `ℝ`, have two equal `x`-residues. (The `−h` shear cancels in every coordinate difference, so the
determinant collapse is the unsheared one applied to `u = x − h`.) -/
theorem sheared_line_x_residue_eq {p k h : ℕ} [Fact p.Prime] (hk : (k : ZMod p) ≠ 0)
    {Xa Ya Xb Yb Xc Yc : ℕ}
    (rA : ((Xa : ZMod p) - h) * (Ya : ZMod p) = k)
    (rB : ((Xb : ZMod p) - h) * (Yb : ZMod p) = k)
    (rC : ((Xc : ZMod p) - h) * (Yc : ZMod p) = k)
    (hcol : Collinear ℝ ({toReal (Xa, Ya), toReal (Xb, Yb), toReal (Xc, Yc)} : Set (ℝ × ℝ))) :
    (Xa : ZMod p) = Xb ∨ (Xa : ZMod p) = Xc ∨ (Xb : ZMod p) = Xc := by
  have hdet := collinear_imp_det3_zero hcol
  simp only [toReal, det3] at hdet
  have hZ : ((Xb : ℤ) - Xa) * ((Yc : ℤ) - Ya) - ((Xc : ℤ) - Xa) * ((Yb : ℤ) - Ya) = 0 := by
    exact_mod_cast hdet
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hZ
  push_cast at hcast
  set ua : ZMod p := (Xa : ZMod p) - h with hua
  set ub : ZMod p := (Xb : ZMod p) - h with hub
  set uc : ZMod p := (Xc : ZMod p) - h with huc
  -- collapse: `k·(ua−ub)(ua−uc)(ub−uc) = 0`
  have key : (k : ZMod p) * ((ua - ub) * (ua - uc) * (ub - uc)) = 0 := by
    rw [hua, hub, huc]
    linear_combination
        (-((Xa : ZMod p) - h) * ((Xb : ZMod p) - h) * ((Xc : ZMod p) - h)) * hcast
      + (((Xb : ZMod p) - h) * ((Xc : ZMod p) - h) * (((Xc : ZMod p) - h) - ((Xb : ZMod p) - h))) * rA
      - (((Xa : ZMod p) - h) * ((Xc : ZMod p) - h) * (((Xc : ZMod p) - h) - ((Xa : ZMod p) - h))) * rB
      + (((Xa : ZMod p) - h) * ((Xb : ZMod p) - h) * (((Xb : ZMod p) - h) - ((Xa : ZMod p) - h))) * rC
  have prod := (mul_eq_zero.mp key).resolve_left hk
  have huv : ∀ {u v : ZMod p}, u - v = 0 → (u + h : ZMod p) = v + h := fun h0 => by
    have := sub_eq_zero.mp h0; rw [this]
  rcases mul_eq_zero.mp prod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · left;  have := huv (u := ua) (v := ub) h1; simpa [hua, hub, sub_add_cancel] using this
    · right; left;  have := huv (u := ua) (v := uc) h2; simpa [hua, huc, sub_add_cancel] using this
  · right; right; have := huv (u := ub) (v := uc) h3; simpa [hub, huc, sub_add_cancel] using this

/-- **The reduction entry point.** Any collinear pinwheel triple has two points in the same residue
class (equal `x`-residue). -/
theorem pinwheel_collinear_same_xres {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : (k : ZMod p) ≠ 0)
    {P Q R : ℕ × ℕ}
    (hP : P ∈ pinwheel p k) (hQ : Q ∈ pinwheel p k) (hR : R ∈ pinwheel p k)
    (hcol : Collinear ℝ ({toReal P, toReal Q, toReal R} : Set (ℝ × ℝ))) :
    (P.1 : ZMod p) = Q.1 ∨ (P.1 : ZMod p) = R.1 ∨ (Q.1 : ZMod p) = R.1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha1, ha2, hPa⟩ := mem_pinwheel hP
  obtain ⟨b, hb1, hb2, hQb⟩ := mem_pinwheel hQ
  obtain ⟨c, hc1, hc2, hRc⟩ := mem_pinwheel hR
  exact sheared_line_x_residue_eq hk
    (pinKeep_rel hodd ha1 ha2 hPa) (pinKeep_rel hodd hb1 hb2 hQb)
    (pinKeep_rel hodd hc1 hc2 hRc) hcol

/-- Equal `x`-residue means equal class: `(P.1 : ZMod p) = Q.1` forces `a = b` for the classes. -/
theorem pinKeep_xres_eq_class {p k : ℕ} (hp : Odd p) {a b : ℕ} (ha : a < p) (hb : b < p)
    {P Q : ℕ × ℕ} (hP : P ∈ pinKeep p k a) (hQ : Q ∈ pinKeep p k b)
    (h : (P.1 : ZMod p) = (Q.1 : ZMod p)) : a = b := by
  have e1 := pinKeep_xres hp ha hP
  have e2 := pinKeep_xres hp hb hQ
  have he : (a : ZMod p) = (b : ZMod p) := add_right_cancel (e1.symm.trans (h.trans e2))
  have : a % p = b % p := (ZMod.natCast_eq_natCast_iff' a b p).mp he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-! ### The crux: the pinwheel is no-three-in-line -/

/-- **The same-class subcase is impossible.** The three kept points of a class are the inner column
`(inner, b), (inner, b+p)` and one outer corner — a right triangle of area `p²/2 ≠ 0`. -/
theorem pinKeep_not_collinear {p k a : ℕ} (hp : Odd p) (_ha : a < p) {P Q R : ℕ × ℕ}
    (hP : P ∈ pinKeep p k a) (hQ : Q ∈ pinKeep p k a) (hR : R ∈ pinKeep p k a)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ¬ Collinear ℝ ({toReal P, toReal Q, toReal R} : Set (ℝ × ℝ)) := by
  have h2 := two_mul_pinH_add_one hp
  have hco := pinOuterX_ne_pinInnerX (p := p) (a := a) hp
  have hp' : (0 : ℝ) < (p : ℝ) := by have : 0 < p := by omega
                                     exact_mod_cast this
  -- `p ≠ 0` in ℝ for the determinant bound
  have hpR : ((pinInnerX p a : ℝ) - pinOuterX p a) ^ 2 = (p : ℝ) ^ 2 := by
    have : pinInnerX p a = pinOuterX p a + p ∨ pinOuterX p a = pinInnerX p a + p := by
      unfold pinInnerX pinOuterX; split <;> omega
    rcases this with h | h <;> rw [h] <;> push_cast <;> ring
  intro hcol
  have hd := collinear_imp_det3_zero hcol
  simp only [toReal, det3] at hd
  unfold pinKeep at hP hQ hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP hQ hR
  -- enumerate the three kept points; the inner-column pair is always two of P,Q,R
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;> rcases hR with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hPQ
      | exact absurd rfl hPR
      | exact absurd rfl hQR
      | (revert hd; push_cast; split <;> intro hd <;>
          nlinarith [hd, hpR, hp', mul_pos hp' hp', mul_pos (mul_pos hp' hp') (mul_pos hp' hp'),
            sq_nonneg ((pinInnerX p a : ℝ) - pinOuterX p a)])

/-- **Slope-`0` safety.** Two pinwheel points sharing a `y`-coordinate are in the same class (the
`y`-residue determines the class via `s ↦ a = k·s⁻¹`). -/
theorem pinwheel_eq_snd_same_xres {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : (k : ZMod p) ≠ 0)
    {P Q : ℕ × ℕ} (hP : P ∈ pinwheel p k) (hQ : Q ∈ pinwheel p k) (hsnd : P.2 = Q.2) :
    (P.1 : ZMod p) = (Q.1 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha1, ha2, hPa⟩ := mem_pinwheel hP
  obtain ⟨b, hb1, hb2, hQb⟩ := mem_pinwheel hQ
  have hy : (hyperbolaY p k a : ZMod p) = (hyperbolaY p k b : ZMod p) := by
    rw [← pinKeep_yres hPa, ← pinKeep_yres hQb, hsnd]
  have hab : a = b := by
    have hres := hyperbolaY_inj_residue hk (res_ne_zero ha1 ha2) (res_ne_zero hb1 hb2) ?_
    · have : a % p = b % p := (ZMod.natCast_eq_natCast_iff' a b p).mp hres
      rwa [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at this
    · -- hyperbolaY equal as naturals from equal residues + both `< p`
      have ha' : hyperbolaY p k a < p := ZMod.val_lt _
      have hb' : hyperbolaY p k b < p := ZMod.val_lt _
      have : (hyperbolaY p k a) % p = (hyperbolaY p k b) % p :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mp hy
      rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
  subst hab
  rw [pinKeep_xres hodd ha2 hPa, pinKeep_xres hodd ha2 hQb]

/-- **Slope-`∞` safety** (the column analogue): two points sharing an `x`-coordinate have the same
`x`-residue. -/
theorem pinwheel_eq_fst_same_xres {p : ℕ} {P Q : ℕ × ℕ} (hfst : P.1 = Q.1) :
    (P.1 : ZMod p) = (Q.1 : ZMod p) :=
  congrArg (fun n : ℕ => (n : ZMod p)) hfst

/-- A kept point of a valid class is a pinwheel point. -/
theorem pinKeep_mem_pinwheel {p k a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < p) {x : ℕ × ℕ}
    (hx : x ∈ pinKeep p k a) : x ∈ pinwheel p k :=
  Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨ha1, ha2⟩, hx⟩

/-- On a collinear triple whose first two points share an `x`-coordinate (but differ), the third
shares it too (the line is vertical). -/
private theorem third_fst_eq {P Q R : ℕ × ℕ}
    (hcol : Collinear ℝ ({toReal P, toReal Q, toReal R} : Set (ℝ × ℝ)))
    (hx : P.1 = Q.1) (hy : P.2 ≠ Q.2) : R.1 = P.1 := by
  have hd := collinear_imp_det3_zero hcol
  simp only [toReal, det3] at hd
  have h1 : (Q.1 : ℝ) = P.1 := by exact_mod_cast hx.symm
  have h2 : (Q.2 : ℝ) ≠ P.2 := fun h => hy (by exact_mod_cast h.symm)
  rw [h1, sub_self, zero_mul, zero_sub, neg_eq_zero] at hd
  have hr : (R.1 : ℝ) - P.1 = 0 := (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr h2)
  have : (R.1 : ℝ) = P.1 := by linarith
  exact_mod_cast this

/-- On a collinear triple whose first two points share a `y`-coordinate (but differ), the third
shares it too (the line is horizontal). -/
private theorem third_snd_eq {P Q R : ℕ × ℕ}
    (hcol : Collinear ℝ ({toReal P, toReal Q, toReal R} : Set (ℝ × ℝ)))
    (hy : P.2 = Q.2) (hx : P.1 ≠ Q.1) : R.2 = P.2 := by
  have hd := collinear_imp_det3_zero hcol
  simp only [toReal, det3] at hd
  have h1 : (Q.2 : ℝ) = P.2 := by exact_mod_cast hy.symm
  have h2 : (Q.1 : ℝ) ≠ P.1 := fun h => hx (by exact_mod_cast h.symm)
  rw [h1, sub_self, mul_zero, sub_zero] at hd
  have hr : (R.2 : ℝ) - P.2 = 0 := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h2)
  have : (R.2 : ℝ) = P.2 := by linarith
  exact_mod_cast this

/-- **The cross-class slope-`±1` diagonal incidence — the genuine HJSW crux.** `P, Q` are the
slope-`±1` diagonal pair of class `a` (distinct columns *and* rows); `R` is a kept point of a
different class `c`, collinear with them. This is impossible: the σ-reflection forces `c` to be the
partner class (`c = b` for slope `−1`, `c = p − b` for slope `+1`, where `b = hyperbolaY p k a`), and
then the drop rule places all three of `c`'s kept points on lines offset by exactly `±p` from the
diagonal — so none lies on it.

The four `(left/right) × (lower/upper)` families of `a` give the line invariants
`x+y = a+b+h+p` (upper-left), `x+y = a+b+h` (lower-right), `y−x = b−a−h` (lower-left),
`y−x = b−a−h+p` (upper-right); each is verified against the partner's three kept points by `omega`. -/
theorem pinwheel_diagonal_false {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : (k : ZMod p) ≠ 0)
    {a c : ℕ} (ha1 : 1 ≤ a) (ha2 : a < p) (hc1 : 1 ≤ c) (hc2 : c < p) (hca : c ≠ a)
    {P Q R : ℕ × ℕ}
    (hPa : P ∈ pinKeep p k a) (hQa : Q ∈ pinKeep p k a) (hRc : R ∈ pinKeep p k c)
    (hx : ¬ P.1 = Q.1) (hy : ¬ P.2 = Q.2)
    (hcol : Collinear ℝ ({toReal P, toReal Q, toReal R} : Set (ℝ × ℝ))) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_mul_pinH_add_one hodd
  have hp0 : 0 < p := by omega
  have hbp : hyperbolaY p k a < p := ZMod.val_lt _
  have hbcp : hyperbolaY p k c < p := ZMod.val_lt _
  have hane : (a : ZMod p) ≠ 0 := res_ne_zero ha1 ha2
  have hcne : (c : ZMod p) ≠ 0 := res_ne_zero hc1 hc2
  have hrelA : (a : ZMod p) * (hyperbolaY p k a : ZMod p) = k := hyperbola_xy_eq hane
  have hrelC : (c : ZMod p) * (hyperbolaY p k c : ZMod p) = k := hyperbola_xy_eq hcne
  have hcaZ : (a : ZMod p) ≠ (c : ZMod p) := by
    intro he
    apply hca
    have := (ZMod.natCast_eq_natCast_iff' a c p).mp he
    rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hc2] at this
    exact this.symm
  have hRx : (R.1 : ZMod p) = (c : ZMod p) + (pinH p : ZMod p) := pinKeep_xres hodd hc2 hRc
  have hRy : (R.2 : ZMod p) = (hyperbolaY p k c : ZMod p) := pinKeep_yres hRc
  have hb1 : 1 ≤ hyperbolaY p k a := by
    rcases Nat.eq_zero_or_pos (hyperbolaY p k a) with h | h
    · rw [h] at hrelA; simp only [Nat.cast_zero, mul_zero] at hrelA; exact absurd hrelA.symm hk
    · exact h
  by_cases hbU : pinH p < hyperbolaY p k a
  · by_cases haL : a ≤ pinH p
    · -- upper-left: slope −1, line `x+y = a+b+h+p`, partner `c=b, bc=a`
      have hin : pinInnerX p a = a + pinH p + p := by unfold pinInnerX; rw [ite_eq_left haL]
      unfold pinKeep at hPa hQa
      simp only [Finset.mem_insert, Finset.mem_singleton, ite_eq_left hbU, hin, pinOuterX] at hPa hQa
      rcases hPa with rfl | rfl | rfl <;> rcases hQa with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | · -- a diagonal pair: derive the line invariant, reflect, contradict
              have hdet := collinear_imp_det3_zero hcol
              simp only [toReal, det3] at hdet
              push_cast at hdet
              have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
              have hfacR : (p : ℝ) * (((a : ℝ) + hyperbolaY p k a + pinH p + p) - (R.1 + R.2)) = 0 := by
                first | linear_combination hdet | linear_combination -hdet
              have hline : R.1 + R.2 = a + hyperbolaY p k a + pinH p + p := by
                have hlineR : (R.1 : ℝ) + R.2 = (a : ℝ) + hyperbolaY p k a + pinH p + p := by
                  rcases mul_eq_zero.mp hfacR with h | h
                  · exact absurd h hpR
                  · linarith
                exact_mod_cast hlineR
              have hmod : (c : ZMod p) + (hyperbolaY p k c : ZMod p)
                  = (a : ZMod p) + (hyperbolaY p k a : ZMod p) := by
                have hc' := congrArg (Nat.cast : ℕ → ZMod p) hline
                push_cast [ZMod.natCast_self] at hc'
                rw [hRx, hRy] at hc'
                linear_combination hc'
              obtain ⟨hcb, hbca⟩ :=
                hyperbola_slope_neg_one_reflection hk hane hrelA hrelC hmod.symm hcaZ
              have hcb' : c = hyperbolaY p k a := by
                have := (ZMod.natCast_eq_natCast_iff' c (hyperbolaY p k a) p).mp hcb
                rwa [Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt hbp] at this
              have hbca' : hyperbolaY p k c = a := by
                have := (ZMod.natCast_eq_natCast_iff' (hyperbolaY p k c) a p).mp hbca
                rwa [Nat.mod_eq_of_lt hbcp, Nat.mod_eq_of_lt ha2] at this
              have hcgt : pinH p < c := by rw [hcb']; exact hbU
              have hinC : pinInnerX p c = c + pinH p - p := by
                unfold pinInnerX; rw [ite_eq_right (by omega : ¬ c ≤ pinH p)]
              rw [← hcb'] at hline
              unfold pinKeep at hRc
              simp only [Finset.mem_insert, Finset.mem_singleton, hbca', hinC, pinOuterX,
                ite_eq_right (by omega : ¬ pinH p < a)] at hRc
              rcases hRc with rfl | rfl | rfl <;> dsimp only at hline ⊢ <;> omega
    · -- upper-right: slope +1, line `y−x = b−a−h+p`, partner `c=p−b, bc=p−a`
      have hin : pinInnerX p a = a + pinH p - p := by unfold pinInnerX; rw [ite_eq_right haL]
      unfold pinKeep at hPa hQa
      simp only [Finset.mem_insert, Finset.mem_singleton, ite_eq_left hbU, hin, pinOuterX] at hPa hQa
      rcases hPa with rfl | rfl | rfl <;> rcases hQa with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | · have hdet := collinear_imp_det3_zero hcol
              have hcast : ((a + pinH p - p : ℕ) : ℝ) = (a : ℝ) + pinH p - p := by
                rw [Nat.cast_sub (by omega : p ≤ a + pinH p)]; push_cast; ring
              simp only [toReal, det3] at hdet
              rw [hcast] at hdet
              push_cast at hdet
              have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
              have hfacR : (p : ℝ) * (((R.2 : ℝ) + a + pinH p) - (R.1 + hyperbolaY p k a + p)) = 0 := by
                first | linear_combination hdet | linear_combination -hdet
              have hline : R.2 + a + pinH p = R.1 + hyperbolaY p k a + p := by
                have hlineR : (R.2 : ℝ) + a + pinH p = (R.1 : ℝ) + hyperbolaY p k a + p := by
                  rcases mul_eq_zero.mp hfacR with h | h
                  · exact absurd h hpR
                  · linarith
                exact_mod_cast hlineR
              have hmod : (hyperbolaY p k a : ZMod p) - (a : ZMod p)
                  = (hyperbolaY p k c : ZMod p) - (c : ZMod p) := by
                have hc' := congrArg (Nat.cast : ℕ → ZMod p) hline
                push_cast [ZMod.natCast_self] at hc'
                rw [hRx, hRy] at hc'
                first | linear_combination hc' | linear_combination -hc'
              obtain ⟨hcb, hbca⟩ :=
                hyperbola_slope_one_reflection hk hane hrelA hrelC hmod hcaZ
              have hcb' : c = p - hyperbolaY p k a := by
                have he : (c : ZMod p) = ((p - hyperbolaY p k a : ℕ) : ZMod p) := by
                  rw [Nat.cast_sub hbp.le, ZMod.natCast_self, hcb]; ring
                have := (ZMod.natCast_eq_natCast_iff' c (p - hyperbolaY p k a) p).mp he
                rwa [Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt (by omega)] at this
              have hbca' : hyperbolaY p k c = p - a := by
                have he : (hyperbolaY p k c : ZMod p) = ((p - a : ℕ) : ZMod p) := by
                  rw [Nat.cast_sub ha2.le, ZMod.natCast_self, hbca]; ring
                have := (ZMod.natCast_eq_natCast_iff' (hyperbolaY p k c) (p - a) p).mp he
                rwa [Nat.mod_eq_of_lt hbcp, Nat.mod_eq_of_lt (by omega)] at this
              have hcle : c ≤ pinH p := by rw [hcb']; omega
              have hinC : pinInnerX p c = c + pinH p + p := by
                unfold pinInnerX; rw [ite_eq_left hcle]
              unfold pinKeep at hRc
              simp only [Finset.mem_insert, Finset.mem_singleton, hbca', hinC, pinOuterX,
                ite_eq_right (by omega : ¬ pinH p < p - a)] at hRc
              rcases hRc with rfl | rfl | rfl <;> dsimp only at hline ⊢ <;> omega
  · by_cases haL : a ≤ pinH p
    · -- lower-left: slope +1, line `y−x = b−a−h`, partner `c=p−b, bc=p−a`
      have hin : pinInnerX p a = a + pinH p + p := by unfold pinInnerX; rw [ite_eq_left haL]
      unfold pinKeep at hPa hQa
      simp only [Finset.mem_insert, Finset.mem_singleton, ite_eq_right hbU, hin, pinOuterX] at hPa hQa
      rcases hPa with rfl | rfl | rfl <;> rcases hQa with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | · have hdet := collinear_imp_det3_zero hcol
              simp only [toReal, det3] at hdet
              push_cast at hdet
              have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
              have hfacR : (p : ℝ) * (((R.1 : ℝ) + hyperbolaY p k a) - (R.2 + a + pinH p)) = 0 := by
                first | linear_combination hdet | linear_combination -hdet
              have hline : R.1 + hyperbolaY p k a = R.2 + a + pinH p := by
                have hlineR : (R.1 : ℝ) + hyperbolaY p k a = (R.2 : ℝ) + a + pinH p := by
                  rcases mul_eq_zero.mp hfacR with h | h
                  · exact absurd h hpR
                  · linarith
                exact_mod_cast hlineR
              have hmod : (hyperbolaY p k a : ZMod p) - (a : ZMod p)
                  = (hyperbolaY p k c : ZMod p) - (c : ZMod p) := by
                have hc' := congrArg (Nat.cast : ℕ → ZMod p) hline
                push_cast [ZMod.natCast_self] at hc'
                rw [hRx, hRy] at hc'
                linear_combination hc'
              obtain ⟨hcb, hbca⟩ :=
                hyperbola_slope_one_reflection hk hane hrelA hrelC hmod hcaZ
              have hcb' : c = p - hyperbolaY p k a := by
                have he : (c : ZMod p) = ((p - hyperbolaY p k a : ℕ) : ZMod p) := by
                  rw [Nat.cast_sub hbp.le, ZMod.natCast_self, hcb]; ring
                have := (ZMod.natCast_eq_natCast_iff' c (p - hyperbolaY p k a) p).mp he
                rwa [Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt (by omega)] at this
              have hbca' : hyperbolaY p k c = p - a := by
                have he : (hyperbolaY p k c : ZMod p) = ((p - a : ℕ) : ZMod p) := by
                  rw [Nat.cast_sub ha2.le, ZMod.natCast_self, hbca]; ring
                have := (ZMod.natCast_eq_natCast_iff' (hyperbolaY p k c) (p - a) p).mp he
                rwa [Nat.mod_eq_of_lt hbcp, Nat.mod_eq_of_lt (by omega)] at this
              have hcgt : pinH p < c := by rw [hcb']; omega
              have hinC : pinInnerX p c = c + pinH p - p := by
                unfold pinInnerX; rw [ite_eq_right (by omega : ¬ c ≤ pinH p)]
              unfold pinKeep at hRc
              simp only [Finset.mem_insert, Finset.mem_singleton, hbca', hinC, pinOuterX,
                ite_eq_left (by omega : pinH p < p - a)] at hRc
              rcases hRc with rfl | rfl | rfl <;> dsimp only at hline ⊢ <;> omega
    · -- lower-right: slope −1, line `x+y = a+b+h`, partner `c=b, bc=a`
      have hin : pinInnerX p a = a + pinH p - p := by unfold pinInnerX; rw [ite_eq_right haL]
      unfold pinKeep at hPa hQa
      simp only [Finset.mem_insert, Finset.mem_singleton, ite_eq_right hbU, hin, pinOuterX] at hPa hQa
      rcases hPa with rfl | rfl | rfl <;> rcases hQa with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | · have hdet := collinear_imp_det3_zero hcol
              have hcast : ((a + pinH p - p : ℕ) : ℝ) = (a : ℝ) + pinH p - p := by
                rw [Nat.cast_sub (by omega : p ≤ a + pinH p)]; push_cast; ring
              simp only [toReal, det3] at hdet
              rw [hcast] at hdet
              push_cast at hdet
              have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
              have hfacR : (p : ℝ) * (((a : ℝ) + hyperbolaY p k a + pinH p) - (R.1 + R.2)) = 0 := by
                first | linear_combination hdet | linear_combination -hdet
              have hline : R.1 + R.2 = a + hyperbolaY p k a + pinH p := by
                have hlineR : (R.1 : ℝ) + R.2 = (a : ℝ) + hyperbolaY p k a + pinH p := by
                  rcases mul_eq_zero.mp hfacR with h | h
                  · exact absurd h hpR
                  · linarith
                exact_mod_cast hlineR
              have hmod : (c : ZMod p) + (hyperbolaY p k c : ZMod p)
                  = (a : ZMod p) + (hyperbolaY p k a : ZMod p) := by
                have hc' := congrArg (Nat.cast : ℕ → ZMod p) hline
                push_cast [ZMod.natCast_self] at hc'
                rw [hRx, hRy] at hc'
                linear_combination hc'
              obtain ⟨hcb, hbca⟩ :=
                hyperbola_slope_neg_one_reflection hk hane hrelA hrelC hmod.symm hcaZ
              have hcb' : c = hyperbolaY p k a := by
                have := (ZMod.natCast_eq_natCast_iff' c (hyperbolaY p k a) p).mp hcb
                rwa [Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt hbp] at this
              have hbca' : hyperbolaY p k c = a := by
                have := (ZMod.natCast_eq_natCast_iff' (hyperbolaY p k c) a p).mp hbca
                rwa [Nat.mod_eq_of_lt hbcp, Nat.mod_eq_of_lt ha2] at this
              have hcle : c ≤ pinH p := by rw [hcb']; omega
              have hinC : pinInnerX p c = c + pinH p + p := by
                unfold pinInnerX; rw [ite_eq_left hcle]
              rw [← hcb'] at hline
              unfold pinKeep at hRc
              simp only [Finset.mem_insert, Finset.mem_singleton, hbca', hinC, pinOuterX,
                ite_eq_left (by omega : pinH p < a)] at hRc
              rcases hRc with rfl | rfl | rfl <;> dsimp only at hline ⊢ <;> omega

/-- **Same-class core.** If `P, Q` lie in the *same* residue class `a`, `R` is any other pinwheel
point, the three are distinct and collinear — then they cannot exist. Vertical (`P.1 = Q.1`) and
horizontal (`P.2 = Q.2`) configurations force `R` into class `a` too (then `pinKeep_not_collinear`);
the remaining configuration is the cross-class slope-`±1` diagonal — `pinwheel_diagonal_false`. -/
theorem pinwheel_same_class_aux {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : (k : ZMod p) ≠ 0)
    {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < p) {P Q R : ℕ × ℕ}
    (hPa : P ∈ pinKeep p k a) (hQa : Q ∈ pinKeep p k a) (hR : R ∈ pinwheel p k)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hcol : Collinear ℝ ({toReal P, toReal Q, toReal R} : Set (ℝ × ℝ))) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc1, hc2, hRc⟩ := mem_pinwheel hR
  by_cases hRa : R ∈ pinKeep p k a
  · exact pinKeep_not_collinear hodd ha2 hPa hQa hRa hPQ hPR hQR hcol
  have hca : c ≠ a := by rintro rfl; exact hRa hRc
  by_cases hx : P.1 = Q.1
  · -- vertical line: `R` shares the `x`-coordinate, hence class `a`
    have hPy : P.2 ≠ Q.2 := fun h => hPQ (Prod.ext hx h)
    have hRx : R.1 = P.1 := third_fst_eq hcol hx hPy
    have he : (R.1 : ZMod p) = (P.1 : ZMod p) := by rw [hRx]
    exact hca (pinKeep_xres_eq_class hodd hc2 ha2 hRc hPa he)
  by_cases hy : P.2 = Q.2
  · -- horizontal line: `R` shares the `y`-coordinate, hence class `a`
    have hRy : R.2 = P.2 := third_snd_eq hcol hy hx
    have hP_pw : P ∈ pinwheel p k := pinKeep_mem_pinwheel ha1 ha2 hPa
    have he : (R.1 : ZMod p) = (P.1 : ZMod p) :=
      pinwheel_eq_snd_same_xres hp hodd hk hR hP_pw hRy
    exact hca (pinKeep_xres_eq_class hodd hc2 ha2 hRc hPa he)
  · -- the cross-class slope-`±1` diagonal incidence (the genuine HJSW crux)
    exact pinwheel_diagonal_false hp hodd hk ha1 ha2 hc1 hc2 hca hPa hQa hRc hx hy hcol

/-- Collinearity depends only on the underlying set, so the triple may be reordered. -/
private theorem collinear_reorder {a b c d e f : ℝ × ℝ}
    (hsub : ({d, e, f} : Set (ℝ × ℝ)) ⊆ {a, b, c})
    (h : Collinear ℝ ({a, b, c} : Set (ℝ × ℝ))) : Collinear ℝ ({d, e, f} : Set (ℝ × ℝ)) :=
  h.subset hsub

/-- **The HJSW pinwheel is no-three-in-line** (fully proven, axiom-clean). Any collinear triple has
two points in one residue class (`pinwheel_collinear_same_xres`); `pinwheel_same_class_aux` then rules
out every configuration — vertical/horizontal force the third into the same class, the same-class
triple is a right triangle (`pinKeep_not_collinear`), and the cross-class slope-`±1` diagonal is
defeated by the σ-reflection + drop rule (`pinwheel_diagonal_false`). -/
theorem pinwheel_noThree {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : (k : ZMod p) ≠ 0) :
    NoThreeCollinear (pinwheel p k) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro P hP Q hQ R hR hcol
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨hPQ, hPR, hQR⟩ := hcon
  obtain ⟨aP, haP1, haP2, hPaP⟩ := mem_pinwheel hP
  obtain ⟨aQ, haQ1, haQ2, hQaQ⟩ := mem_pinwheel hQ
  obtain ⟨aR, haR1, haR2, hRaR⟩ := mem_pinwheel hR
  rcases pinwheel_collinear_same_xres hp hodd hk hP hQ hR hcol with h | h | h
  · -- P, Q share a class
    obtain rfl : aP = aQ := pinKeep_xres_eq_class hodd haP2 haQ2 hPaP hQaQ h
    exact pinwheel_same_class_aux hp hodd hk haP1 haP2 hPaP hQaQ hR hPQ hPR hQR hcol
  · -- P, R share a class; reorder to (P, R, Q)
    obtain rfl : aP = aR := pinKeep_xres_eq_class hodd haP2 haR2 hPaP hRaR h
    refine pinwheel_same_class_aux hp hodd hk haP1 haP2 hPaP hRaR hQ hPR hPQ (Ne.symm hQR)
      (collinear_reorder ?_ hcol)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; tauto
  · -- Q, R share a class; reorder to (Q, R, P)
    obtain rfl : aQ = aR := pinKeep_xres_eq_class hodd haQ2 haR2 hQaQ hRaR h
    refine pinwheel_same_class_aux hp hodd hk haQ1 haQ2 hQaQ hRaR hP hQR (Ne.symm hPQ) (Ne.symm hPR)
      (collinear_reorder ?_ hcol)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢; tauto

/-- **The HJSW `3(p−1)` lower bound (existence form).** For an odd prime `p` the `2p × 2p` grid
carries `3(p−1)` points with no three collinear. -/
theorem hjsw_pinwheel_exists {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ s : Finset (ℕ × ℕ), IsGridSet (2 * p) s ∧ NoThreeCollinear s ∧ s.card = 3 * (p - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hk : ((1 : ℕ) : ZMod p) ≠ 0 := by rw [Nat.cast_one]; exact one_ne_zero
  exact ⟨pinwheel p 1, pinwheel_grid hodd hp.pos, pinwheel_noThree hp hodd hk,
    pinwheel_card hodd hp.pos⟩

/-- **The HJSW `3(p−1)` lower bound**: `maxNoThreeInLine (2p) ≥ 3(p−1)` for odd
primes `p`. With `p ≈ N/2` this is the `(3/2 − ε)N` constant. -/
theorem three_mul_pred_le_maxNoThreeInLine {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    3 * (p - 1) ≤ maxNoThreeInLine (2 * p) := by
  obtain ⟨s, hg, h3, hc⟩ := hjsw_pinwheel_exists hp hodd
  exact le_csSup (bddAbove_grid (2 * p)) ⟨s, hc.symm, hg, h3⟩

/-- **The HJSW bound, lifted to every larger grid** (the `2p×2p` pinwheel sits inside any
`N×N` grid with `2p ≤ N`): `3(p−1) ≤ maxNoThreeInLine N` for every odd prime `p` with `2p ≤ N`.
The `(3/2 − ε)N` density for *all* large `N` is the corollary obtained by choosing a prime
`p ≈ N/2` — which needs prime-in-short-interval (PNT-grade) input beyond Bertrand's postulate. -/
theorem three_mul_pred_le_maxNoThreeInLine_of_le {p N : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hN : 2 * p ≤ N) : 3 * (p - 1) ≤ maxNoThreeInLine N := by
  obtain ⟨s, hg, h3, hc⟩ := hjsw_pinwheel_exists hp hodd
  exact le_csSup (bddAbove_grid N) ⟨s, hc.symm, hg.mono hN, h3⟩

end LeanFormalizations.NoThreeInLine
