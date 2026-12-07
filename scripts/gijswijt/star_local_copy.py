#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Local version of the copy-length probe.  Over ALL starts S in {2,3}^n, run the orbit to death;
for every generated 2 at i >= n and every q >= QMIN with V[i+q] = 3 and Z = V[i+1:i+q] such that
curl(Z3Z3Z) = 2, let j = longest match V[i+q+1+t] = Z3[t] (t < q, Z3 = Z then 3), counting only
generated letters inside the orbit.  So j = q means the full factor 2 Z 3 Z 3.
Prints, per n, the histogram of (q - 1) - j over hits with j >= q - 1 - SLACK (how close the
second period gets to complete), and the max q with j = q - 1 (that is, 2 Z 3 Z generated).
Usage: ./star_local_copy.py NLO NHI [QMIN] [SLACK]"""
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import numpy as np
from numba import njit, prange
from rotten_roots import curl_full
from star_local import zz_curl


@njit(parallel=True, cache=True)
def sweep(n, cap, qmin, slack):
    N = 1 << n
    H = np.zeros((N, slack + 2), np.int64)   # H[code, d] counts gaps d = q - j (0 = full 2Z3Z3)
    MJ = np.full((N, 64), -1, np.int64)      # MJ[code, q] = max j over hits with that q
    bestq = np.zeros(N, np.int64)            # largest q with 2 Z 3 Z (j >= q - 1)
    for code in prange(N):
        V = np.zeros(n + cap + 2, np.int64)
        for i in range(n): V[i] = 2 + ((code >> (n - 1 - i)) & 1)
        end = n
        while end < n + cap:
            k = curl_full(V, end)
            if k == 1 or k >= 4: break
            V[end] = k; end += 1
        for i in range(n, end):
            if V[i] != 2: continue
            for q in range(qmin, (end - i) // 2 + 1):
                if i + q >= end: break
                if V[i + q] != 3: continue
                j = 0
                while j < q and i + q + 1 + j < end:
                    want = 3 if j == q - 1 else V[i + 1 + j]
                    if V[i + q + 1 + j] != want: break
                    j += 1
                d = q - j
                if q < 64 and j > MJ[code, q]:
                    if zz_curl(V, i, q) == 2: MJ[code, q] = j
                if d > slack: continue
                if zz_curl(V, i, q) != 2: continue
                H[code, d] += 1
                if d <= 1 and q > bestq[code]: bestq[code] = q
    return H, bestq, MJ


def main():
    nlo, nhi = int(sys.argv[1]), int(sys.argv[2])
    qmin = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    slack = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    for n in range(nlo, nhi + 1):
        H, bq, MJ = sweep(n, 600, qmin, slack)
        mj = MJ.max(axis=0)
        print(f"n={n}: max second-period match j by q: " +
              ' '.join(f"{q}:{int(mj[q])}" for q in range(qmin, 64) if mj[q] >= 0))
        tot = H.sum(axis=0)
        print(f"n={n} q>={qmin}: hits by gap q-j (0 = full 2Z3Z3, 1 = 2Z3Z): "
              f"{dict(enumerate(tot.tolist()))}; max q with gap<=1: {int(bq.max())}", flush=True)


if __name__ == "__main__":
    main()
