#!/usr/bin/env -S uv run --quiet python3
"""Class-merging symmetrisation for HarmonicTriangle on quasi-random class graphons (exact arithmetic).

A graphon has, per part i, class weights w[i] and densities A[i][x][y] for arcs part i -> part i+1.
harm = sum over class triples of (triangle mass) / S, S = sum of the three arc codegrees (t = 1 scale);
HarmonicTriangle at t = 1 is harm >= 1/2.  merge(w, A, p) collapses part p to one class by averaging.
Merging keeps the part sizes and the (linear) degree constraints, so a monotone merge would reduce
every k to the proved k = 1 case.  Usage: merge_graphon.py  (prints the recorded counterexample).
"""
from fractions import Fraction as F
from itertools import product

def harm(w, A):
    k = [len(x) for x in w]
    cod = [[[sum(w[(i + 2) % 3][z] * A[(i + 1) % 3][y][z] * A[(i + 2) % 3][z][x] for z in range(k[(i + 2) % 3]))
             for y in range(k[(i + 1) % 3])] for x in range(k[i])] for i in range(3)]
    tot = F(0)
    for x, y, z in product(range(k[0]), range(k[1]), range(k[2])):
        m = w[0][x] * w[1][y] * w[2][z] * A[0][x][y] * A[1][y][z] * A[2][z][x]
        if m: tot += m / (cod[0][x][y] + cod[1][y][z] + cod[2][z][x])
    return tot

def rot(w, A):
    return [w[1], w[2], w[0]], [A[1], A[2], A[0]]

def merge(w, A, p):
    for _ in range(p): w, A = rot(w, A)
    W = sum(w[0])
    row = [sum(w[0][x] * A[0][x][y] for x in range(len(w[0]))) / W for y in range(len(w[1]))]
    col = [[sum(A[2][z][x] * w[0][x] for x in range(len(w[0]))) / W] for z in range(len(w[2]))]
    w, A = [[W], w[1], w[2]], [[row], A[1], col]
    for _ in range((3 - p) % 3): w, A = rot(w, A)
    return w, A

def is_cluster(w, A, t=1):
    n = [sum(x) for x in w]
    if max(n) - min(n) < t: return False
    for i in range(3):
        j, l = (i + 1) % 3, (i + 2) % 3
        for x in range(len(w[i])):
            deg = sum(A[i][x][y] * w[j][y] for y in range(len(w[j]))) + sum(A[l][z][x] * w[l][z] for z in range(len(w[l])))
            if deg < n[j] + t: return False
    return True

# Recorded counterexample to "some part's merge does not increase harm" (Lean ArcCodegree.MergeMonotoneK2).
W_CE = [[F(39, 10), F(31, 10)], [F(13, 5), F(19, 10)], [F(3), F(13, 5)]]
A_CE = [[[F(1), F(1, 50)], [F(0), F(3, 4)]], [[F(1), F(0)], [F(1), F(1)]], [[F(1, 6), F(1)], [F(1), F(1)]]]

if __name__ == "__main__":
    h = harm(W_CE, A_CE)
    print("cluster", is_cluster(W_CE, A_CE), "2*harm", float(2 * h))
    for p in range(3):
        wm, Am = merge(W_CE, A_CE, p)
        print("part", p, "merged cluster", is_cluster(wm, Am), "harm/harm(merge)", h / harm(wm, Am), float(h / harm(wm, Am)))
