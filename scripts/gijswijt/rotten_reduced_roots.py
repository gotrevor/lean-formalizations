#!/usr/bin/env -S uv run --quiet --with numba --with numpy --with pytest python3
"""Root search for the reduced case of CLSW Conjecture 22.  An alive 3-event with exponent 3 pins
V[:L] = Y'3Y'3Y' (L = 3q - 1, curl 2); every start S = V[:n] with 2q <= n <= L has this orbit.
For each root Y' run the orbit to death and look for ANY exact power 2 :: V[:M] = (2Z')^d,
d >= 2, M > L (stronger than a 2-event, which needs d = 3 and curl V[:M] = 2).

With `return`, instead look for a later copy of the whole event word immediately
after b.  This tests a stronger proposed obstruction than absence of later powers.
Offsets are zero-based in V, measured from the beginning of the event word.

Usage: rotten_reduced_roots.py QMIN QMAX [control] [return] [after=2|3] [stats] [cap=N]
       rotten_reduced_roots.py test
Control: q=4, a=2, Y'=223 returns after 3 at offset 21.
"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full

@njit(cache=True)
def b_return(V, end, L, b):
    """First positive start offset of a complete copy of V[:L] preceded by b."""
    for j in range(1, end - L + 1):
        if V[j - 1] != b:
            continue
        match = True
        for i in range(L):
            if V[j + i] != V[i]:
                match = False
                break
        if match:
            return j
    return -1

@njit(cache=True)
def b_power(V, M, b):
    m = M + 1
    for p in range(1, m // 2 + 1):
        if m % p or V[p - 1] != b: continue
        ok = True
        for i in range(p, M):
            if V[i] != V[i - p]: ok = False; break
        if ok: return p
    return 0

@njit(parallel=True, cache=True)
def search(q, cap, a=3, b=2, returns=False, tails=None):
    N = 1 << (q - 1)
    found = np.full(N, -1, np.int64); valid = np.zeros(N, np.int64); capped = np.zeros(N, np.int64)
    for code in prange(N):
        L = 3 * q - 1
        V = np.zeros(L + cap + 2, np.int64)
        for i in range(q - 1): V[i] = 2 + ((code >> (q - 2 - i)) & 1)
        for r in range(2):
            V[q - 1 + r * q] = a
            for i in range(q - 1): V[q + r * q + i] = V[i]
        if curl_full(V, L) != 2: continue
        valid[code] = 1
        end = L
        while end < L + cap:
            k = curl_full(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        if end >= L + cap: capped[code] = 1
        if tails is not None:
            tails[code] = end - L
        if returns:
            found[code] = b_return(V, end, L, b)
        else:
            for M in range(L + 1, end + 1):
                if b_power(V, M, b) > 0: found[code] = M; break
    return found, valid, capped

if __name__ == "__main__":
    if sys.argv[1:] == ["test"]:
        import subprocess
        from pathlib import Path
        raise SystemExit(subprocess.call([
            sys.executable, "-m", "pytest", "-q",
            str(Path(__file__).with_name("test_rotten_reduced_roots.py")),
        ]))
    # optional third arg "control": the mirrored family (2-event, then 3-powers), which has hits
    a, b = (2, 3) if "control" in sys.argv[3:] else (3, 2)
    b = next((int(x[6:]) for x in sys.argv[3:] if x.startswith("after=")), b)
    if b not in (2, 3):
        raise SystemExit("after must be 2 or 3")
    cap = next((int(x[4:]) for x in sys.argv[3:] if x.startswith("cap=")), 400)
    returns = "return" in sys.argv[3:]
    for q in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        tails = np.full(1 << (q - 1), -1, np.int64) if "stats" in sys.argv[3:] else None
        f, v, c = search(q, cap, a, b, returns, tails)
        hits = np.nonzero(f >= 0)[0]
        target = f"return after {b}" if returns else f"later {b}-power"
        msg = f"q={q}: a={a}: roots with curl(Y'aY'aY')=2: {int(v.sum())}, {target}: {len(hits)}, alive at cap {cap}: {int(c.sum())}"
        if len(hits):
            coordinate = "offset" if returns else "M"
            msg += f" e.g. Y'={format(int(hits[0]), f'0{q-1}b').replace('0','2').replace('1','3')} {coordinate}={int(f[hits[0]])}"
        if tails is not None:
            msg += f", max generated 2/3 tail: {int(tails.max())}, tails >= 2q: {int((tails >= 2*q).sum())}"
        print(msg, flush=True)
