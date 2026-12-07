#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Bad suffix patterns for funnel entry.  W = 3*U[:11]; its orbit is V = 3U.  At each step L
(prefix V[:L], L = 12..123, letter V[L] next) with local curl c0 = V[L] (or 1 at death), a prefix X
changes the letter iff some power suffix of X+V[:L] crossing the seam has exponent c > c0.  Such a
power with period q needs V[:L] to be q-periodic and X to continue that period backwards for
c*q - L letters.  List the minimal patterns (L, q, c, the forced suffix of X), then predict how many
X of each length interfere, and compare with the brute-force counts 1, 2, 4, 8, 16, 32, 65."""
import json, sys
FUN = json.load(open("funnels.json"))
V = [int(c) for c in FUN["U"]]          # 3U, 124 letters
pats = set()
for L in range(12, len(V) + 1):
    c0 = V[L] if L < len(V) else 1
    pre = V[:L]
    for q in range(1, L):
        if any(pre[i] != pre[i + q] for i in range(L - q)): continue   # V[:L] must have period q
        for c in range(c0 + 1, 5):
            need = c * q - L
            if need <= 0: continue
            # X must end with the backward periodic continuation of pre with period q, length need
            suf = tuple(pre[(-k) % q] for k in range(need, 0, -1))
            pats.add(suf)
            break   # the smallest exceeding exponent gives the weakest (shortest) requirement
minimal = [p for p in pats if not any(o != p and len(o) < len(p) and p[-len(o):] == o for o in pats)]
print("minimal bad suffix patterns:", sorted((len(p), "".join(map(str, p))) for p in minimal))
def interferes(X): return any(len(X) >= len(p) and tuple(X[-len(p):]) == p for p in minimal)
for f in range(12, int(sys.argv[1]) + 1):
    cnt = 0
    for code in range(1 << f):
        X = [2 + ((code >> (f - 1 - i)) & 1) for i in range(f)]
        if interferes(X): cnt += 1
    print(f"|X| = {f} (plus the forced 3 = {f + 1}): predicted interfering {cnt}")

# Random validation of the entry theorem on long X: prediction (no factor V[:12], no bad suffix)
# versus the actual orbit.
if len(sys.argv) > 2:
    import numpy as np, random
    from fuel import run
    random.seed(7)
    fac = "".join(map(str, V[:12]))
    agree = disagree = 0; counter = None
    for trial in range(int(sys.argv[2])):
        f = random.randint(15, 120)
        X = [random.choice((2, 3)) for _ in range(f)]
        if fac in "".join(map(str, X + [3])): continue
        pred = not interferes(X)
        end, w, _ = run(np.array(X + V[:12], np.int64), 600)
        actual = [int(v) for v in w[:end]] == X + V
        if pred == actual: agree += 1
        else:
            disagree += 1; counter = counter or ("".join(map(str, X)), pred, actual)
    print(f"random X (15..120 letters, no factor 3U[:11]): agree {agree}, disagree {disagree}", counter or "")
