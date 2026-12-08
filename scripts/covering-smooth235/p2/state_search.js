// HKLT Problem 2, level-state model (lap 10, 2026-12-08).
//
// Space Z/2^a x Z/45; cells c = (u, v), u in Z/9, v in Z/5.  At 2-adic level i the uncovered set is
// described by its points p in Z/2^i, each with the set W_p of cells still uncovered at p.  The
// future only depends on the MULTISET {W_p : W_p nonempty}: every later ball (depth > i) lies under
// one depth-i point.  One level = split every point into two children (same W), then each family d
// active at that depth places ONE ball: one child q and one residue rho mod d, W_q -= cls(d, rho).
// Families: d = 1 (depth >= 3), 3, 5 (depth >= 1), 9, 15, 45 (depth >= 0).  Level 0 has no split.
// A covering with cap a  <=>  the state at level a is empty.
//
// Mode "min": minimal total uncovered count u = sum |W_p| per level (control: HKLT Section 6 table,
// 36, 40, 51, 52, 52, ...).  Mode "reach": closure search for the empty state, pruning states that
// can never finish (N >= 7 points, or u >= 79: N' >= 2N - 6, u' >= 2u - 78).
//
// Pruning by domination: S <= S' (S easier) iff an injection p -> p' with W_p subset W'_p'.
// Only the easiest states are kept.  Symmetry: cells under (S3 wr S3) x S5, canonical forms.

'use strict';
const ROWS = 9, COLS = 5;
// mask: array of 9 row patterns (5 bits each), packed into a Number key = sum row[u] * 32^u
const P32 = []; for (let u = 0; u < ROWS; u++) P32.push(Math.pow(32, u));
function pack(rows) { let k = 0; for (let u = 0; u < ROWS; u++) k += rows[u] * P32[u]; return k; }
function unpack(k) { const r = new Array(ROWS); for (let u = 0; u < ROWS; u++) { r[u] = k % 32; k = Math.floor(k / 32); } return r; }
const POP = []; for (let x = 0; x < 32; x++) { let c = 0; for (let b = 0; b < 5; b++) if (x >> b & 1) c++; POP.push(c); }
function popk(rows) { let s = 0; for (let u = 0; u < ROWS; u++) s += POP[rows[u]]; return s; }

// class masks as row arrays
function clsRows(d, rho) {
  const r = new Array(ROWS).fill(0);
  for (let u = 0; u < ROWS; u++) for (let v = 0; v < COLS; v++) {
    const x = crt(u, v); // integer mod 45
    if (x % d === rho) r[u] |= 1 << v;
  }
  return r;
}
function crt(u, v) { for (let x = 0; x < 45; x++) if (x % 9 === u && x % 5 === v) return x; }
const FAMS = [1, 3, 9, 5, 15, 45];
const CLS = {}; for (const d of FAMS) { CLS[d] = []; for (let rho = 0; rho < d; rho++) CLS[d].push(clsRows(d, rho)); }
function famsAt(i) { return i === 0 ? [9, 15, 45] : (i <= 2 ? [3, 9, 5, 15, 45] : FAMS); }

// ---------- symmetry: rows u in Z/9 with blocks by u mod 3; columns v in Z/5 (all of S5)
function perms(n) { if (n === 0) return [[]]; const out = []; for (const p of perms(n - 1)) for (let i = 0; i <= p.length; i++) { const q = p.slice(); q.splice(i, 0, n - 1); out.push(q); } return out; }
const S3 = perms(3), S5 = perms(5);
const COLTAB = S5.map(t => { const tab = new Array(32); for (let x = 0; x < 32; x++) { let y = 0; for (let v = 0; v < 5; v++) if (x >> v & 1) y |= 1 << t[v]; tab[x] = y; } return tab; });
// row perms: block perm b (S3) and within-block perms w0,w1,w2: row u = r + 3t -> b[r] + 3 w_r[t]
const ROWPERMS = [];
for (const b of S3) for (const w0 of S3) for (const w1 of S3) for (const w2 of S3) {
  const w = [w0, w1, w2]; const s = new Array(9);
  for (let r = 0; r < 3; r++) for (let t = 0; t < 3; t++) s[r + 3 * t] = b[r] + 3 * w[r][t];
  ROWPERMS.push(s);
}
// NOTE: is (S3 wr S3) really a symmetry?  Family 3 classes = blocks {u : u mod 3 = r}; family 9 = rows;
// families 15, 45 = (block, column), (row, column).  A permutation of Z/9 preserving the partition into
// residue classes mod 3 maps every class to a class.  Yes.

function canon(state) { // state: array of row arrays; returns sorted array of keys (canonical)
  const N = state.length;
  // invariants for pruning candidates: row signature = sorted popcounts over points
  let best = null;
  const rsig = []; for (let u = 0; u < 9; u++) { const a = state.map(p => POP[p[u]]).sort((x, y) => x - y); rsig.push(a.join(',')); }
  const csig = []; for (let v = 0; v < 5; v++) { const a = state.map(p => { let c = 0; for (let u = 0; u < 9; u++) if (p[u] >> v & 1) c++; return c; }).sort((x, y) => x - y); csig.push(a.join(',')); }
  // candidate row perms: image sequence of row signatures must be lexicographically minimal
  let bestRowSeq = null; const rowCands = [];
  for (const s of ROWPERMS) {
    const seq = new Array(9); for (let u = 0; u < 9; u++) seq[s[u]] = rsig[u];
    const key = seq.join('|');
    if (bestRowSeq === null || key < bestRowSeq) { bestRowSeq = key; rowCands.length = 0; rowCands.push(s); }
    else if (key === bestRowSeq) rowCands.push(s);
  }
  let bestColSeq = null; const colCands = [];
  for (let ti = 0; ti < S5.length; ti++) {
    const t = S5[ti]; const seq = new Array(5); for (let v = 0; v < 5; v++) seq[t[v]] = csig[v];
    const key = seq.join('|');
    if (bestColSeq === null || key < bestColSeq) { bestColSeq = key; colCands.length = 0; colCands.push(ti); }
    else if (key === bestColSeq) colCands.push(ti);
  }
  const keys = new Array(N);
  for (const s of rowCands) for (const ti of colCands) {
    const tab = COLTAB[ti];
    for (let p = 0; p < N; p++) { const rows = state[p]; let k = 0; for (let u = 0; u < 9; u++) k += tab[rows[u]] * P32[s[u]]; keys[p] = k; }
    const sorted = keys.slice().sort((x, y) => x - y);
    if (best === null || lexLess(sorted, best)) best = sorted;
  }
  return best;
}
function lexLess(a, b) { for (let i = 0; i < a.length; i++) { if (a[i] !== b[i]) return a[i] < b[i]; } return false; }

// ---------- domination
function subsetRows(a, b) { for (let u = 0; u < 9; u++) if (a[u] & ~b[u]) return false; return true; }
function dominates(S, T) { // S easier than T: injection S-points -> T-points with containment
  if (S.length > T.length) return false;
  const n = S.length, m = T.length; const adj = [];
  for (let i = 0; i < n; i++) { adj.push([]); for (let j = 0; j < m; j++) if (subsetRows(S[i], T[j])) adj[i].push(j); if (!adj[i].length) return false; }
  const match = new Array(m).fill(-1);
  function aug(i, seen) { for (const j of adj[i]) { if (seen[j]) continue; seen[j] = 1; if (match[j] < 0 || aug(match[j], seen)) { match[j] = i; return true; } } return false; }
  for (let i = 0; i < n; i++) if (!aug(i, new Array(m).fill(0))) return false;
  return true;
}

// ---------- one level transition
function stepStates(state, fams, opts) {
  // state: array of row arrays (nonempty).  Returns map key -> state of successors (before global pruning).
  let cur = new Map();
  const children = []; for (const p of state) { if (opts.noSplit) children.push(p.slice()); else { children.push(p.slice()); children.push(p.slice()); } }
  cur.set(stKey(children), children);
  for (let fi = 0; fi < fams.length; fi++) {
    const d = fams[fi]; const remaining = fams.length - fi - 1;
    const next = new Map();
    for (const T of cur.values()) {
      let any = false; const seenMask = new Set();
      for (let q = 0; q < T.length; q++) {
        const mk = pack(T[q]); if (mk === 0 || seenMask.has(mk)) continue; seenMask.add(mk);
        for (let rho = 0; rho < d; rho++) {
          const c = CLS[d][rho]; let hit = false; for (let u = 0; u < 9; u++) if (T[q][u] & c[u]) { hit = true; break; }
          if (!hit) continue; any = true;
          const T2 = T.map(x => x); const nr = T[q].map((x, u) => x & ~c[u]); T2[q] = nr;
          const T3 = T2.filter(x => pack(x) !== 0);
          if (opts.reach) { // prune never-finish
            if (T3.length - remaining > 6) continue;
          }
          const k = stKey(T3); if (!next.has(k)) next.set(k, T3);
        }
      }
      if (!any) { const k = stKey(T); if (!next.has(k)) next.set(k, T); }
    }
    cur = next;
  }
  return cur;
}
function stKey(T) { return T.map(pack).sort((x, y) => x - y).join(','); }
function uOf(T) { let s = 0; for (const p of T) s += popk(p); return s; }

function prune(states) { // states: array of state; canonicalize, dedupe, keep domination-minimal
  const m = new Map();
  for (const S of states) { const ck = canon(S); const k = ck.join(','); if (!m.has(k)) m.set(k, ck.map(unpack)); }
  let arr = Array.from(m.values());
  arr.sort((a, b) => a.length - b.length || uOf(a) - uOf(b));
  const kept = [];
  for (const S of arr) { let dom = false; for (const K of kept) if (dominates(K, S)) { dom = true; break; } if (!dom) kept.push(S); }
  return kept;
}

module.exports = { pack, unpack, CLS, FAMS, famsAt, canon, dominates, stepStates, prune, uOf, popk };

function expandFamily(pool, d, remaining, reach) {
  const out = [];
  for (const T of pool) {
    let any = false; const seenMask = new Set();
    for (let q = 0; q < T.length; q++) {
      const mk = pack(T[q]); if (seenMask.has(mk)) continue; seenMask.add(mk);
      for (let rho = 0; rho < d; rho++) {
        const c = CLS[d][rho]; let hit = false; for (let u = 0; u < 9; u++) if (T[q][u] & c[u]) { hit = true; break; }
        if (!hit) continue; any = true;
        const T2 = T.slice(); T2[q] = T[q].map((x, u) => x & ~c[u]);
        const T3 = T2.filter(x => pack(x) !== 0);
        if (reach && T3.length - remaining > 5) continue;
        out.push(T3);
      }
    }
    if (!any) out.push(T);
  }
  return out;
}
module.exports.expandFamily = expandFamily;
// Sound never-finish tests: for a cell weight y >= 0, Phi = sum_c y_c m_c (m_c = #points whose W
// contains c) satisfies Phi' >= 2 Phi - cap(y), cap(y) = sum_d max_rho y(cls(d, rho)).  So Phi >= cap
// is permanent and the state never empties.  Weights used: uniform (cap 78), a cell (6), a row (18),
// a column (26), a block mod 3 (42), block x column (14).
function cellMass(T) { const m = new Array(45).fill(0); for (const p of T) for (let u = 0; u < 9; u++) for (let v = 0; v < 5; v++) if (p[u] >> v & 1) m[u * 5 + v]++; return m; }
function potentialOK(T) {
  const m = cellMass(T); let tot = 0; for (const x of m) tot += x; if (tot >= 78) return false;
  for (let u = 0; u < 9; u++) { let r = 0; for (let v = 0; v < 5; v++) { r += m[u * 5 + v]; if (m[u * 5 + v] >= 6) return false; } if (r >= 18) return false; }
  for (let v = 0; v < 5; v++) { let c = 0; for (let u = 0; u < 9; u++) c += m[u * 5 + v]; if (c >= 26) return false; }
  for (let r = 0; r < 3; r++) { let b = 0; for (let v = 0; v < 5; v++) { let g = 0; for (let t = 0; t < 3; t++) g += m[(r + 3 * t) * 5 + v]; b += g; if (g >= 14) return false; } if (b >= 42) return false; }
  return true;
}
module.exports.potentialOK = potentialOK; module.exports.cellMass = cellMass;

if (require.main === module) {
  const mode = process.argv[2] || 'min';
  const maxLevel = +(process.argv[3] || 5);
  const reach = mode === 'reach';
  const full = new Array(9).fill(31);
  let states = [[full]];
  for (let i = 0; i <= maxLevel; i++) {
    const fams = famsAt(i);
    let pool = i === 0 ? states : states.map(S => S.concat(S.map(p => p.slice())));
    for (let fi = 0; fi < fams.length; fi++) {
      pool = expandFamily(pool, fams[fi], fams.length - fi - 1, reach);
      if (reach) pool = pool.filter(T => uOf(T) - 0 <= 78 + 78 || true);
      pool = prune(pool);
      console.error(`  level ${i} fam ${fams[fi]}: pool ${pool.length}`);
    }
    if (reach) pool = prune(pool.filter(T => T.length <= 5 && potentialOK(T)));
    states = pool;
    const us = states.map(uOf); const minU = Math.min(...us);
    const Ns = states.map(s => s.length);
    console.log(`level ${i}: ${states.length} minimal states, min u = ${minU}, N range ${Math.min(...Ns)}..${Math.max(...Ns)}, empty: ${states.some(s => s.length === 0)}`);
  }
}
