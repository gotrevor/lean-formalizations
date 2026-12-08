/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.List.Basic

/-!
# HKLT Problem 2: the level-state game, computational definitions

Definitions only, so that the certificate chunks (`Problem2Cert*.lean`, expensive
`decide +kernel` runs) depend on this file alone.  Semantics and soundness: `Problem2Game.lean`.
**Do not edit these definitions casually: every chunk rebuilds.**

A *point* `W : Pt` is a set of cells `(u, v) ∈ ℤ/9 × ℤ/5` (cell `x mod 45` has `u = x mod 9`,
`v = x mod 5`), stored as nine `5`-bit row masks.  A *state* `T : St` is the list of the points at
`2`-adic level `k` that still have uncovered cells.  A *family* `f = (b, c)` is the odd part
`d = 3^b 5^c ∣ 45`; its class with residue `(α, β)` is the cell set `u ≡ α (3^b), v ≡ β (5^c)`.
-/

namespace LeanFormalizations.CoveringSmooth235.P2Game

/-- A point: nine row masks (bit `v` of row `u` = cell `(u, v)` uncovered). -/
abbrev Pt := List ℕ
/-- A state: the points at the current level. -/
abbrev St := List Pt
/-- A family `(b, c)`: odd part `3^b 5^c`. -/
abbrev Fam := ℕ × ℕ

/-- The six families `d = 1, 3, 9, 5, 15, 45`. -/
def fams : List Fam := [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]

/-- Least `2`-adic depth of a family under least modulus `6`. -/
def i0 (f : Fam) : ℕ := if f = (0, 0) then 3 else if f = (1, 0) ∨ f = (0, 1) then 1 else 0

/-- Families with a class at depth `k`. -/
def famsAt (k : ℕ) : List Fam := fams.filter fun f => decide (i0 f ≤ k)

def row (W : Pt) (u : ℕ) : ℕ := W.getD u 0

/-- Cell `(u, v)` lies in the point. -/
def memB (W : Pt) (u v : ℕ) : Bool := (row W u).testBit v

/-- Columns of the class `(f, β)` in a row. -/
def cmask (f : Fam) (β : ℕ) : ℕ :=
  if f.2 = 0 then (if β = 0 then 31 else 0) else (if β < 5 then 2 ^ β else 0)

/-- Remove the class `(f, α, β)` from a point. -/
def rmPt (f : Fam) (α β : ℕ) (W : Pt) : Pt :=
  (List.range 9).map fun u =>
    if u % 3 ^ f.1 = α then row W u ^^^ (row W u &&& cmask f β) else row W u

/-- Remove the class `(f, α, β)` from point `i`. -/
def rmAt (T : St) (i : ℕ) (f : Fam) (α β : ℕ) : St :=
  T.mapIdx fun j W => if j = i then rmPt f α β W else W

/-- The class `(f, α, β)` meets the point. -/
def meets (f : Fam) (α β : ℕ) (W : Pt) : Bool :=
  (List.range 9).any fun u => u % 3 ^ f.1 == α && (row W u &&& cmask f β) != 0

/-- Point `i` is the first occurrence of its value. -/
def firstOcc (T : St) (i : ℕ) : Bool := !((T.take i).contains (T.getD i []))

/-- One level down: every point splits into two children (interleaved). -/
def dbl (T : St) : St := T.flatMap fun W => [W, W]

/-- The children of a branch on family `f`: first-occurrence points, classes that meet. -/
def kids (T : St) (f : Fam) : List St :=
  (List.range T.length).flatMap fun i =>
    if firstOcc T i then
      (List.range (3 ^ f.1)).flatMap fun α =>
        (List.range (5 ^ f.2)).filterMap fun β =>
          if meets f α β (T.getD i []) then some (rmAt T i f α β) else none
    else []

/-! ### Symmetry and embedding -/

/-- Image of a row mask under the column map `τ`. -/
def colImg (τ : List ℕ) (x : ℕ) : ℕ :=
  ((List.range 5).map fun v => if x.testBit v then 2 ^ τ.getD v 0 else 0).foldr (· ||| ·) 0

/-- Image of a point under the cell map `(s, τ)`, computed through `r = s⁻¹` on rows. -/
def img (r τ : List ℕ) (W : Pt) : Pt :=
  (List.range 9).map fun u' => colImg τ (row W (r.getD u' 0))

/-- `s` preserves residues mod `3` (one way), `r` is a right inverse of `s`, `τ` maps into `ℤ/5`. -/
def symOK (s r τ : List ℕ) : Bool :=
  (List.range 9).all (fun u' => r.getD u' 0 < 9 && s.getD (r.getD u' 0) 0 == u') &&
  (List.range 9).all (fun u => (s.getD u 0) % 3 == (s.getD (u % 3) 0) % 3) &&
  (List.range 5).all (fun v => τ.getD v 0 < 5)

def subPt (A B : Pt) : Bool := (List.range 9).all fun u => (row A u &&& row B u) == row A u

def nodupB : List ℕ → Bool
  | [] => true
  | x :: l => !l.contains x && nodupB l

/-- `E` embeds into `T` along the injection `g`, pointwise as cell sets. -/
def embOK (E T : St) (g : List ℕ) : Bool :=
  g.length == E.length && nodupB g &&
    (List.range E.length).all fun j => g.getD j 0 < T.length && subPt (E.getD j []) (T.getD (g.getD j 0) [])

/-- A child justification: index into the reference list, then `s, r, τ, g`. -/
abbrev Just := ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- A reference: `(k, rem, E)`, a state proved elsewhere. -/
abbrev Ref := ℕ × List Fam × St

def justOK (refs : List Ref) (k : ℕ) (rem : List Fam) (C : St) (j : Just) : Bool :=
  j.1 < refs.length &&
  match refs.getD j.1 (0, [], []), j.2 with
  | (k', rem', E), (s, r, τ, g) =>
    k' == k && rem' == rem && symOK s r τ && embOK E (C.map (img r τ)) g

/-! ### Leaf certificates -/

/-- Weight of cell `(u, v)` at point `i` (rows of five). -/
def yw (ys : List (List ℕ)) (i u v : ℕ) : ℕ := (ys.getD i []).getD (u * 5 + v) 0

/-- Weight supported on the point. -/
def zw (T : St) (ys : List (List ℕ)) (i u v : ℕ) : ℕ :=
  if memB (T.getD i []) u v then yw ys i u v else 0

/-- Total weight. -/
def tot (T : St) (ys : List (List ℕ)) : ℕ :=
  ((List.range T.length).map fun i =>
    ((List.range 9).map fun u => ((List.range 5).map fun v => zw T ys i u v).sum).sum).sum

/-- Weight of the class `(f, α, β)` at point `i`, summed over the class members only. -/
def clsW (T : St) (ys : List (List ℕ)) (i : ℕ) (f : Fam) (α β : ℕ) : ℕ :=
  ((List.range (9 / 3 ^ f.1)).map fun j =>
    ((List.range (5 / 5 ^ f.2)).map fun l => zw T ys i (α + 3 ^ f.1 * j) (β + 5 ^ f.2 * l)).sum).sum

/-- The largest class weight of family `f`. -/
def sMax (T : St) (ys : List (List ℕ)) (f : Fam) : ℕ :=
  ((List.range T.length).flatMap fun i => (List.range (3 ^ f.1)).flatMap fun α =>
    (List.range (5 ^ f.2)).map fun β => clsW T ys i f α β).foldr max 0

/-- Four times the cap of family `f` at level `k`. -/
def cap4 (k : ℕ) (rem : List Fam) (f : Fam) : ℕ :=
  4 * (if rem.contains f then 1 else 0) + 2 ^ (3 - max 1 (i0 f - k))

def leafOK (k : ℕ) (T : St) (rem : List Fam) (ys : List (List ℕ)) : Bool :=
  rem.all (fams.contains ·) && 0 < tot T ys &&
    (fams.map fun f => sMax T ys f * cap4 k rem f).sum ≤ 4 * tot T ys

/-! ### Entries -/

/-- How an entry is proved. -/
inductive ECert
  | leaf (ys : List (List ℕ))
  | br (js : List Just)
  | nx (j : Just)

def entryOK (refs : List Ref) (k : ℕ) (rem : List Fam) (T : St) : ECert → Bool
  | .leaf ys => leafOK k T rem ys
  | .br js =>
    match rem with
    | [] => false
    | f :: rem' =>
      0 < js.length && (kids T f).length == js.length &&
        ((kids T f).zip js).all fun p => justOK refs k rem' p.1 p.2
  | .nx j => rem.isEmpty && justOK refs (k + 1) (famsAt (k + 1)) (dbl T) j

end LeanFormalizations.CoveringSmooth235.P2Game
