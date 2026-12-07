#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Which cube periods justify the generated 3s of a reduced-case orbit?
Root Y' in {2,3}^(q-1) (exhaustive if 2^(q-1) <= LIMIT, else SAMPLES random roots), orbit of
Y'3Y'3Y' (curl 2) run to death.  For every generated 3 at index >= 3q-1, record EVERY period x
such that V[:n] ends in a cube of period x.  Prints, per q, the largest period seen and how many roots reach each largest period.
The minimal-counterexample argument for claim (star) needs, at the final 3 of a copy, a cube of
period y > q; so 'no cube period above 21' would settle (star) for q >= 21.
Usage: ./star_cubeperiods.py QLO QHI [SAMPLES] [SEED]"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full

LIMIT = 1 << 25   # exhaustive up to q = 26 (memory is O(roots))


@njit(parallel=True, cache=True)
def run(q, codes, cap, PMAX):
    N = codes.shape[0]
    H = np.zeros(N, np.int64)   # per root: the largest cube period at a generated 3
    valid = np.zeros(N, np.int64)
    L = 3 * q - 1
    for j in prange(N):
        code = codes[j]
        V = np.zeros(L + cap + 2, np.int64)
        for i in range(q - 1): V[i] = 2 + ((code >> (q - 2 - i)) & 1)
        for r in range(2):
            V[q - 1 + r * q] = 3
            for i in range(q - 1): V[q + r * q + i] = V[i]
        if curl_full(V, L) != 2: continue
        valid[j] = 1
        end = L
        while end < L + cap:
            k = curl_full(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        for n in range(L, end):
            if V[n] != 3: continue
            for x in range(1, n // 3 + 1):
                ok = True
                for i in range(2 * x):
                    if V[n - 3 * x + i] != V[n - 2 * x + i]: ok = False; break
                if ok and x > H[j]: H[j] = x
    return H, valid


def main():
    qlo, qhi = int(sys.argv[1]), int(sys.argv[2])
    samples = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    rng = np.random.default_rng(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    PMAX = 400
    for q in range(qlo, qhi + 1):
        if (1 << (q - 1)) <= LIMIT:
            codes = np.arange(1 << (q - 1), dtype=np.int64); mode = "exhaustive"
        else:
            codes = rng.integers(0, 1 << min(q - 1, 62), size=samples, dtype=np.int64); mode = f"{samples} random"
        H, valid = run(q, codes, 1000, PMAX)
        vals, cnt = np.unique(H[valid == 1], return_counts=True)
        print(f"q={q} ({mode}, valid roots {int(valid.sum())}): max cube period {int(H.max())}; "
              f"roots by their largest cube period: {dict(zip(vals.tolist(), cnt.tolist()))}", flush=True)


if __name__ == "__main__":
    main()
