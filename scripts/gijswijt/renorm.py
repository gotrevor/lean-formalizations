#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Renormalization test.  Take the zero-run sequence r of a lossy-machine orbit; for each i
compute curl(r[:i]) and tabulate (curl, r[i]) pairs.  A functional table = a derived machine."""
import sys
from collections import Counter
import numpy as np
from lossy import curl_capped
from runs import orbit

M = int(sys.argv[1]); lamarr = np.zeros(M + 2, np.int64)
for i, ch in enumerate(sys.argv[2]): lamarr[2 + i] = int(ch)
start = np.array([int(c) for c in sys.argv[3]], np.int64)
w = orbit(start, lamarr, M, int(sys.argv[4]))
s = ''.join(map(str, w))[len(start):]
r = [len(x) for x in s.split('1')][:-1]
skip = int(sys.argv[5]) if len(sys.argv) > 5 else 3
tab = Counter()
ra = np.array(r, np.int64)
for i in range(skip, len(r)):
    c = curl_capped(ra, i, 50)
    tab[(c, r[i])] += 1
for k in sorted(tab): print(k, tab[k])
