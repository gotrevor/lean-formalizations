# p2: HKLT Problem 2 probes (lap 10, 2026-12-08)

Level-state model (`state_search.js` header): the uncovered set at 2-adic level k is a multiset of
cell sets W_p ⊆ Z/45; one level doubles each point, each family removes one class from one child.

- `lp.js`: per-point fluid LP (dual weights y_p on W_p, family caps).  Value >= 1 => never finishes.
- `dfs.js ORDER MAXK`: adaptive certificate DFS (memo on canonical states).  `1,3,5,9,15,45 4`:
  certified, 1307 nodes, 1155 leaves -> `dfs_leaves.json` (regenerable, ~1 min).
- `verify_leaves.py`: exact rational re-check of every leaf certificate (independent class tables).
- `gen_control.js`: known-answer control on HKLT Thm 1.8(viii)'s covering (L = 2^6 3^3 5): every
  node on its trajectory must be UNcertified (0/58 certified).  Paper typo: modulus 320 is
  `(111110|*|4)` (six bits), not `(11110|*|4)`.
- `conc_dfs.js`: memo-free BoxCheck-style canonical DFS (size estimate for a Lean checker).
- `state_search.js min L`: reproduces HKLT §6 minimum uncovered counts (36, 40 at levels 0, 1).
- `cell_sat.py`, `cover_sat.py`: plain CNF encodings; CDCL fails even small instances (retired).
