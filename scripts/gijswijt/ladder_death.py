#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""How the lossy sibling's ladder orbit dies: final curl, the last 30 letters, and for the top
root P at anchor a, how far the current period-P run extends and its exponent at death."""
import sys
import numpy as np
from lossy import curl_capped, omega
from chaindepth_lossy import orbit, depth

lam = np.array([0, 0, 0, 0, 1], np.int64); M = 4
n = int(sys.argv[1]); P = int(sys.argv[2])
best, arg = omega(n, lam, M, 20000, 2)
s = np.array([(arg >> (n - 1 - i)) & 1 for i in range(n)], np.int64)
w, end = orbit(s, lam, M, 20000)
_, a = depth(w, n, end, M)
c = curl_capped(w, end, M + 1)
print("end", end, "final curl", c, "last 30", "".join(map(str, w[end-30:end])))
run_end = a
while run_end < end and (run_end - a < P or w[run_end] == w[run_end - P]): run_end += 1
print(f"period-{P} run from anchor {a}: length {run_end - a} = {(run_end - a)/P:.3f} periods, breaks at {run_end}")
# where does the orbit's last copy structure sit: largest q with w[end-2q:end-q]==w[end-q:end] fails -> curl 1
for q in range(1, 40):
    pass
