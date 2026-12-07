#!/usr/bin/env -S uv run --quiet python3
"""Decompose the exponent-3 survivor into 1-terminated blocks and print the block-length word."""
import os, sys
os.environ["STRICT"] = "1"
from fractions import Fraction
import relax_frac
n, w = relax_frac.search(2, 8, Fraction(3), int(sys.argv[1]))
s = ''.join(map(str, w))
blocks = s.split('1')[:-1]
lens = [len(b) for b in blocks]
print(lens[:200])
from collections import Counter
print(Counter(lens))
# second level: block-length word as letters
code = ''.join({3: 'a', 2: 'b', 1: 'c'}.get(x, str(x)) for x in lens[1:])
print(code[:300])
