#!/usr/bin/env -S uv run --quiet --with numpy python3
"""Value of the min-in-degree deletion game behind partCount (Lean ArcCodegree.partCount).

State: part sizes n = (n0, n1, n2) and slack lower bounds t = (t0, t1, t2) (sigma(v) = deg(v) - |V_{j+1}| >= t_j).
Each round the adversary picks the minimum in-degrees m_j in [t_j, n_{j-1}]; we pick a part j, collect
the proved gain tau(v_j) >= m_j * max(0, t_j + m_{j-1} - m_j) for its in-degree argmin v_j, and delete
v_j: n_j -= 1, t_{j+1} -= 1.  The game value is a lower bound on tau for every graph in the state that
uses only per-part minima.  partCount's strategy shows value >= t0 t1 t2.
--max adds the maximum in-degrees M_j >= m_j (M_j <= n_{j-1}) and a second move: delete the in-degree
argmax w of V_j, gain out(w) * (t_{j+1} + M_j - M_{j+1}) >= max(0, n_{j+1} + t_j - M_j) * max(0, t_{j+1} + M_j - M_{j+1})
(its out-neighbours u have in(u) <= M_{j+1}, and tau(w -> u) >= t_{j+1} + in(w) - in(u)).
Usage: deletion_game.py T            (controls K(t,t,t), K(t,t,2t), then the anti sizes (t, y, 2t), slack t)
       deletion_game.py pv A B C T0 T1 T2 --max   (principal variation: adversary's (m, M), our move, gain)
       deletion_game.py pure T N [--cmp]   (pure one-part strategies; --cmp: pure minus game value, needs --max)
       deletion_game.py scan T N     (min of value / t^3 over t-unbalanced sizes in [t, N]^3, slack t, split by min part < 2t)
"""
import sys, functools, json, itertools
import numpy as np

MAX = "--max" in sys.argv or "--edge" in sys.argv
# --edge (implies --max): restrict the adversary to edge-count-consistent states.  Each v in V_j has
# in(v) + out(v) >= n_{j+1} + t_j; summing over V_j, e(V_{j-1},V_j) + e(V_j,V_{j+1}) >= n_j (n_{j+1} + t_j),
# and e(V_{j-1},V_j) <= m_j + (n_j - 1) M_j.  Sound: every real graph's (m, M) satisfies it.
EDGE = "--edge" in sys.argv

@functools.lru_cache(maxsize=None)
def V(n, t):
    if MAX: return VM(n, t)
    if min(n) == 0: return 0
    # slack lower bounds may go negative; clipping them at 0 is unsound (real slacks reach -1)
    if any(t[j] > n[(j - 1) % 3] for j in range(3)): return float("inf")   # no graph has this state
    rng = [np.arange(max(0, t[j]), n[(j - 1) % 3] + 1) for j in range(3)]
    M = np.meshgrid(*rng, indexing="ij")
    best = None
    for j in range(3):
        mj, mp = M[j], M[(j - 1) % 3]
        g = mj * np.maximum(0, t[j] + mp - mj)
        n2 = list(n); n2[j] -= 1
        t2 = list(t); t2[(j + 1) % 3] -= 1
        tot = g + V(tuple(n2), tuple(t2))
        best = tot if best is None else np.maximum(best, tot)
    return float(best.min())

@functools.lru_cache(maxsize=None)
def VM(n, t):
    """Game value with both moves; the adversary picks (m_j, M_j), t_j <= m_j <= M_j <= n_{j-1}."""
    if min(n) == 0: return 0
    # slack lower bounds may go negative; clipping them at 0 is unsound (real slacks reach -1)
    if any(t[j] > n[(j - 1) % 3] for j in range(3)): return float("inf")
    pairs = [[(m, M) for m in range(max(0, t[j]), n[(j - 1) % 3] + 1) for M in range(m, n[(j - 1) % 3] + 1)] for j in range(3)]
    P = [np.array(p) for p in pairs]
    G = np.meshgrid(*[np.arange(len(p)) for p in pairs], indexing="ij")
    m = [P[j][G[j], 0] for j in range(3)]; M = [P[j][G[j], 1] for j in range(3)]
    best = None
    for j in range(3):
        n2 = list(n); n2[j] -= 1
        t2 = list(t); t2[(j + 1) % 3] -= 1
        rest = V(tuple(n2), tuple(t2))
        ga = m[j] * np.maximum(0, t[j] + m[(j - 1) % 3] - m[j])
        gb = np.maximum(0, n[(j + 1) % 3] + t[j] - M[j]) * np.maximum(0, t[(j + 1) % 3] + M[j] - M[(j + 1) % 3])
        tot = np.maximum(ga, gb) + rest
        best = tot if best is None else np.maximum(best, tot)
    if EDGE:
        ok = np.ones(best.shape, dtype=bool)
        for j in range(3):
            k = (j + 1) % 3
            ok &= m[j] + (n[j] - 1) * M[j] + m[k] + (n[k] - 1) * M[k] >= n[j] * (n[k] + t[j])
        if not ok.any(): return float("inf")
        best = np.where(ok, best, np.inf)
    return float(best.min())

@functools.lru_cache(maxsize=None)
def VMem(n, t, m, M):
    """Memory game: the state carries each part's min/max in-degree (m_j, M_j), and the adversary only
    picks transitions a real graph allows.  Deleting v from V_j (p = j-1, q = j+1):
      V_p: (m_p, M_p) frozen (its in-degrees count V_q, untouched);
      V_j: A (argmin) keeps M_j, m_j' in [m_j, M_j]; B (argmax) keeps m_j, M_j' in [m_j, M_j];
      V_q: in-degrees drop by at most 1, so m_q' in {m_q - 1, m_q}, M_q' in {M_q - 1, M_q}, M_q' <= n_j - 1.
    Validity: max(0, t_j) <= m_j <= M_j <= n_{j-1}.  Our move maximises gain + worst child."""
    if min(n) == 0: return 0
    if any(not (max(0, t[j]) <= m[j] <= M[j] <= n[(j - 1) % 3]) for j in range(3)): return float("inf")
    best = -1
    for j in range(3):
        p, q = (j - 1) % 3, (j + 1) % 3
        n2 = list(n); n2[j] -= 1; t2 = list(t); t2[q] -= 1
        ga = m[j] * max(0, t[j] + m[p] - m[j])
        gb = max(0, n[q] + t[j] - M[j]) * max(0, t[q] + M[j] - M[q])
        for kind, g in (("A", ga), ("B", gb)):
            if n2[j] == 0: worst = 0
            else:
                own = [(x, M[j]) for x in range(m[j], M[j] + 1)] if kind == "A" else [(m[j], x) for x in range(m[j], M[j] + 1)]
                if n2[j] == 1: own = [(a, b) for a, b in own if a == b]
                nq = [(a, b) for a in (m[q] - 1, m[q]) for b in (M[q] - 1, M[q]) if 0 <= a <= b and (n[q] > 1 or a == b)]
                worst = float("inf")
                for oj in own:
                    for oq in nq:
                        m2 = list(m); M2 = list(M); m2[j], M2[j] = oj; m2[q], M2[q] = oq
                        worst = min(worst, VMem(tuple(n2), tuple(t2), tuple(m2), tuple(M2)))
            best = max(best, g + worst)
    return best

def VMemRoot(n, t):
    """Memory game value: the adversary picks the initial (m, M) freely."""
    rng = [[(a, b) for a in range(max(0, t[j]), n[(j - 1) % 3] + 1) for b in range(a, n[(j - 1) % 3] + 1)] for j in range(3)]
    return min(VMem(n, t, (a[0], b[0], c[0]), (a[1], b[1], c[1])) for a in rng[0] for b in rng[1] for c in rng[2])

_LO, _HI = {}, {}   # memory-game bound cache: value >= _LO[key], value < _HI[key]

def mem_children(n, t, m, M, j, kind):
    """The adversary's legal successors after deleting V_j's argmin (A) or argmax (B); see VMem."""
    p, q = (j - 1) % 3, (j + 1) % 3
    n2 = list(n); n2[j] -= 1; t2 = list(t); t2[q] -= 1
    if n2[j] == 0: return None
    own = [(x, M[j]) for x in range(m[j], M[j] + 1)] if kind == "A" else [(m[j], x) for x in range(m[j], M[j] + 1)]
    if n2[j] == 1: own = [(a, b) for a, b in own if a == b]
    nq = [(a, b) for a in (m[q] - 1, m[q]) for b in (M[q] - 1, M[q]) if 0 <= a <= b and (n[q] > 1 or a == b)]
    out = []
    for oj in own:
        for oq in nq:
            m2 = list(m); M2 = list(M); m2[j], M2[j] = oj; m2[q], M2[q] = oq
            out.append((tuple(n2), tuple(t2), tuple(m2), tuple(M2)))
    return out

def mem_cert(n, t, m, M, need):
    """Is the memory-game value of this state >= need?  Threshold search with a bound cache."""
    if need <= 0: return True
    if min(n) == 0: return False
    if any(not (max(0, t[j]) <= m[j] <= M[j] <= n[(j - 1) % 3]) for j in range(3)): return True   # impossible state
    key = (n, t, m, M)
    if _LO.get(key, 0) >= need: return True
    if _HI.get(key, float("inf")) <= need: return False
    mv = []
    for j in range(3):
        p, q = (j - 1) % 3, (j + 1) % 3
        mv.append((m[j] * max(0, t[j] + m[p] - m[j]), j, "A"))
        mv.append((max(0, n[q] + t[j] - M[j]) * max(0, t[q] + M[j] - M[q]), j, "B"))
    mv.sort(reverse=True)
    ok = False
    for g, j, kind in mv:
        ch = mem_children(n, t, m, M, j, kind)
        if ch is None:
            if g >= need: ok = True; break
            continue
        if all(mem_cert(*c, need - g) for c in ch): ok = True; break
    if ok: _LO[key] = max(_LO.get(key, 0), need)
    else: _HI[key] = min(_HI.get(key, float("inf")), need)
    return ok

def mem_cert_root(n, t, need):
    """Memory-game certificate tau >= need for every cluster with sizes n and slack bounds t, or the first
    initial (m, M) where it fails."""
    rng = [[(a, b) for a in range(max(0, t[j]), n[(j - 1) % 3] + 1) for b in range(a, n[(j - 1) % 3] + 1)] for j in range(3)]
    for a in rng[0]:
        for b in rng[1]:
            for c in rng[2]:
                mm, MM = (a[0], b[0], c[0]), (a[1], b[1], c[1])
                if not mem_cert(n, t, mm, MM, need): return False, (mm, MM)
    return True, None

def step_gain(n, t, j):
    """Guaranteed gain of one deletion from V_j: min over the adversary's (m_{j-1}, m_j <= M_j, M_{j+1})
    of max(A_j, B_j).  A_j is worst at m_{j-1} = max(0, t_{j-1}); B_j is worst at M_{j+1} = n_j."""
    mp = max(0, t[(j - 1) % 3]); Mn = n[j]
    lo, hi = max(0, t[j]), n[(j - 1) % 3]
    if lo > hi or max(0, t[(j + 1) % 3]) > Mn: return float("inf")
    best = float("inf")
    for m in range(lo, hi + 1):
        A = m * max(0, t[j] + mp - m)
        for M in range(m, hi + 1):
            B = max(0, n[(j + 1) % 3] + t[j] - M) * max(0, t[(j + 1) % 3] + M - Mn)
            best = min(best, max(A, B))
    return best

def pure(n, t, j):
    """Pure strategy: delete all of V_j; the sum of guaranteed step gains (a lower bound on V)."""
    n, t, tot = list(n), list(t), 0
    while n[j] > 0 and min(n) > 0:
        g = step_gain(n, t, j)
        if g == float("inf"): return tot
        tot += g; n[j] -= 1; t[(j + 1) % 3] -= 1
    return tot

def pv(n, t, depth=0, maxdepth=40):
    """Principal variation of the --max game: the adversary's best (m, M), our best reply, and the child."""
    if min(n) == 0 or depth >= maxdepth: return
    pairs = [[(m, M) for m in range(max(0, t[j]), n[(j - 1) % 3] + 1) for M in range(m, n[(j - 1) % 3] + 1)] for j in range(3)]
    best = None
    for c in itertools.product(*pairs):
        m = [x[0] for x in c]; M = [x[1] for x in c]; opts = []
        for j in range(3):
            n2 = list(n); n2[j] -= 1; t2 = list(t); t2[(j + 1) % 3] -= 1
            ga = m[j] * max(0, t[j] + m[(j - 1) % 3] - m[j])
            gb = max(0, n[(j + 1) % 3] + t[j] - M[j]) * max(0, t[(j + 1) % 3] + M[j] - M[(j + 1) % 3])
            opts.append((max(ga, gb) + VM(tuple(n2), tuple(t2)), j, "A" if ga >= gb else "B", max(ga, gb), tuple(n2), tuple(t2)))
        o = max(opts)
        if best is None or o[0] < best[0][0]: best = (o, m, M)
    o, m, M = best
    print("  " * depth, n, t, "V", o[0], "adv m", m, "M", M, "-> del", o[1], o[2], "gain", o[3])
    pv(o[4], o[5], depth + 1, maxdepth)

if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.argv = [x for x in sys.argv if x not in ("--max", "--edge")]
    if sys.argv[1] == "pv":   # pv a b c t0 t1 t2 --max: principal variation
        a, b, c, x, y, z = map(int, sys.argv[2:8]); pv((a, b, c), (x, y, z)); sys.exit(0)
    if sys.argv[1] == "pure":   # pure T N [--cmp]: min over t-unbalanced sizes <= N of max_j pure_j / t^3 (split by min part < 2t)
        t, N = int(sys.argv[2]), int(sys.argv[3]); rows = []
        for a in range(t, N + 1):
            for b in range(t, N + 1):
                for c in range(t, N + 1):
                    if max(a, b, c) - min(a, b, c) < t: continue
                    p = max(pure((a, b, c), (t, t, t), j) for j in range(3))
                    rows.append((p / t ** 3, (a, b, c)) if "--cmp" not in sys.argv else ((p - V((a, b, c), (t, t, t))) / t ** 3, (a, b, c)))
        rows.sort()
        small = [r for r in rows if min(r[1]) < 2 * t]; big = [r for r in rows if min(r[1]) >= 2 * t]
        print(json.dumps(dict(t=t, N=N, cmp="--cmp" in sys.argv, worst_some_part_below_2t=small[:4], worst_all_parts_2t=big[:4])))
        sys.exit(0)
    if sys.argv[1] == "memscan":   # memscan T N [--small]: memory-game certificate of tau >= ceil(3t^3/2), sizes in [t, N]
        t, N = int(sys.argv[2]), int(sys.argv[3]); need = -(-3 * t ** 3 // 2); bad = 0
        for a in range(t, N + 1):
            for b in range(t, N + 1):
                for c in range(t, N + 1):
                    if max(a, b, c) - min(a, b, c) < t or ("--small" in sys.argv and min(a, b, c) >= 2 * t): continue
                    if len(_LO) + len(_HI) > 2 * 10 ** 7: _LO.clear(); _HI.clear()
                    ok, wit = mem_cert_root((a, b, c), (t, t, t), need)
                    bad += not ok
                    print(json.dumps(dict(n=(a, b, c), need=need, cert=ok, fail_at=wit)), flush=True)
        print(json.dumps(dict(t=t, N=N, small_only="--small" in sys.argv, failures=bad)), flush=True)
        sys.exit(0)
    if sys.argv[1] == "scan":
        t, N = int(sys.argv[2]), int(sys.argv[3]); rows = []
        for a in range(t, N + 1):
            for b in range(t, N + 1):
                for c in range(t, N + 1):
                    if max(a, b, c) - min(a, b, c) < t: continue
                    rows.append((V((a, b, c), (t, t, t)) / t ** 3, (a, b, c)))
        rows.sort()
        small = [r for r in rows if min(r[1]) < 2 * t]; big = [r for r in rows if min(r[1]) >= 2 * t]
        print(json.dumps(dict(t=t, N=N, worst_some_part_below_2t=small[:4], worst_all_parts_2t=big[:4])))
        sys.exit(0)
    t = int(sys.argv[1])
    print("K(t,t,t)", V((t, t, t), (t, t, t)) / t ** 3, "K(t,t,2t)", V((t, t, 2 * t), (2 * t, t, t)) / t ** 3)
    for y in range(t, 2 * t + 1):
        print("anti", (t, y, 2 * t), V((t, y, 2 * t), (t, t, t)) / t ** 3, "  dir", (2 * t, y, t), V((2 * t, y, t), (t, t, t)) / t ** 3)
