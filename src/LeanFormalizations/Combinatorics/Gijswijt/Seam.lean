/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanFormalizations.Combinatorics.Gijswijt.CNC

/-!
# The seam lemma: when does a prefix change an orbit?

Prefixing `P` to a start `W` changes nothing until some step where a power suffix *crossing the
seam* beats `W`'s own curling number.  And a crossing power with exponent `k` and period `q` forces
the `W`-side word to be `q`-periodic with `k * q` exceeding its length.  These two facts turn
"does history interfere?" into a finite check against the periodic structure of the orbit of `W`.
-/

namespace LeanFormalizations.Gijswijt

/-- **Seam lemma.**  If the prefix never changes the curling number, it never changes the orbit. -/
theorem ext_append_of_curl_eq {P W : List ℕ} {T : ℕ}
    (h : ∀ t < T, curl (P ++ ext W t) = curl (ext W t)) :
    ∀ t ≤ T, ext (P ++ W) t = P ++ ext W t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ext, ext, ih (by omega), h t (by omega), List.append_assoc]

/-- A power `Y^k` is `|Y|`-periodic. -/
theorem flatten_replicate_periodic (Y : List ℕ) (k : ℕ) :
    ∀ j, j + Y.length < ((List.replicate k Y).flatten).length →
      ((List.replicate k Y).flatten).getD j 0 = ((List.replicate k Y).flatten).getD (j + Y.length) 0 := by
  intro j hj
  rcases k with _ | k
  · simp at hj
  set Z := (List.replicate k Y).flatten with hZ
  have h1 : (List.replicate (k + 1) Y).flatten = Y ++ Z := by
    rw [List.replicate_succ, List.flatten_cons]
  have h2 : (List.replicate (k + 1) Y).flatten = Z ++ Y := by
    rw [List.replicate_succ', List.flatten_append]
    simp [hZ]
  have hlen : ((List.replicate (k + 1) Y).flatten).length = Z.length + Y.length := by
    rw [h2, List.length_append]
  rw [hlen] at hj
  conv_lhs => rw [h2]
  conv_rhs => rw [h1]
  rw [List.getD_append _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

/-- **A winning seam power forces periodicity.**  If `P ++ V` has a larger curling number than
`V`, the winning power has some period `q` with `curl (P ++ V) * q > |V|`, and `V` is
`q`-periodic. -/
theorem seam_witness {P V : List ℕ} (hV : V ≠ []) (h : curl V < curl (P ++ V)) :
    ∃ q, 0 < q ∧ V.length < curl (P ++ V) * q ∧
      ∀ i, i + q < V.length → V.getD i 0 = V.getD (i + q) 0 := by
  have hPV : P ++ V ≠ [] := by simp [hV]
  obtain ⟨X, Y, hY, hXY⟩ := (curl_isGreatest hPV).1
  set k := curl (P ++ V) with hk
  set Yk := (List.replicate k Y).flatten with hYk
  have hYklen : Yk.length = k * Y.length := by simp [hYk]
  have hsufYk : Yk <:+ P ++ V := ⟨X, hXY.symm⟩
  have hsufV : V <:+ P ++ V := List.suffix_append _ _
  have hlt : V.length < k * Y.length := by
    by_contra hge
    rw [Nat.not_lt] at hge
    have hs : Yk <:+ V := List.suffix_of_suffix_length_le hsufYk hsufV (by omega)
    obtain ⟨A, hA⟩ := hs
    have : k ≤ curl V := curl_ge ⟨A, Y, hY, hA.symm⟩
    omega
  refine ⟨Y.length, List.length_pos_of_ne_nil hY, hlt, ?_⟩
  obtain ⟨A, hA⟩ := List.suffix_of_suffix_length_le hsufV hsufYk (by omega)
  intro i hi
  have hper := flatten_replicate_periodic Y k (A.length + i)
    (by rw [← hYk, ← hA, List.length_append]; omega)
  rw [← hYk, ← hA, List.getD_append_right _ _ _ _ (by omega),
    List.getD_append_right _ _ _ _ (by omega)] at hper
  convert hper using 2 <;> omega

end LeanFormalizations.Gijswijt
