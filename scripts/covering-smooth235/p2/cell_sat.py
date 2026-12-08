#!/usr/bin/env python3
"""Cell-model SAT encoding for HKLT Problem 2 style questions (lap 10, 2026-12-08).

Space: Z/2^A x Z/45 (CRT form of Z/(2^A 45)).  A class is (i, d, tag): 2-adic depth i (modulus 2^i),
odd part d | 45.  It picks i bits (x mod 2^i) and a residue rho mod d (one-hot), and covers the
points (x2, x45) with x2 = pos mod 2^i, x45 = rho mod d.

Usage:
  cell_sat.py A [--tails] [--drop i:d[:k],...] [--out f.cnf]
    --tails : add a second class at depth A for every family d (the chain tail 2^(A+1) ^ d of
              HKLT Thm 1.10: the relaxation R(A)).
    --drop  : remove classes (i:d means the class of depth i, family d; i:d:1 the tail copy).
Emits DIMACS to --out (default stdout) and a sidecar .map json for decoding.
"""
import sys, json, itertools

I0 = {1: 3, 3: 1, 9: 0, 5: 1, 15: 0, 45: 0}  # least depth with 2^i d >= 6


def build(A, tails=False, drop=(), extra=()):
    classes = []
    for d, i0 in I0.items():
        for i in range(i0, A + 1):
            classes.append((i, d, 0))
        if tails:
            classes.append((A, d, 1))
    classes += list(extra)
    classes = [c for c in classes if c not in drop]
    return classes


def encode(A, classes, sym=True):
    nv = 0
    def new():
        nonlocal nv
        nv += 1
        return nv
    cls = []
    bits, onehot = {}, {}
    for k, (i, d, t) in enumerate(classes):
        bits[k] = [new() for _ in range(i)]
        onehot[k] = [new() for _ in range(d)]
        cls.append(onehot[k][:])  # ALO
        # AMO sequential (d <= 45): pairwise is fine
        for a, b in itertools.combinations(onehot[k], 2):
            cls.append([-a, -b])
    # y variables: y[k][(pos, rho)] -> bits == pos and onehot[rho]
    y = {}
    for k, (i, d, t) in enumerate(classes):
        for pos in range(2 ** i):
            for rho in range(d):
                v = new()
                y[(k, pos, rho)] = v
                for j in range(i):
                    lit = bits[k][j] if (pos >> j) & 1 else -bits[k][j]
                    cls.append([-v, lit])
                cls.append([-v, onehot[k][rho]])
    for x2 in range(2 ** A):
        for x45 in range(45):
            cl = []
            for k, (i, d, t) in enumerate(classes):
                cl.append(y[(k, x2 % (2 ** i), x45 % d)])
            cls.append(cl)
    if sym:
        # tree symmetry of the 2-adic tree: the shallowest class gets position 0
        k0 = min(range(len(classes)), key=lambda k: classes[k][0])
        for b in bits[k0]:
            cls.append([-b])
    return nv, cls, bits, onehot


def main():
    args = sys.argv[1:]
    A = int(args[0])
    tails = '--tails' in args
    drop = []
    out = None
    if '--drop' in args:
        for s in args[args.index('--drop') + 1].split(','):
            p = [int(z) for z in s.split(':')]
            drop.append((p[0], p[1], p[2] if len(p) > 2 else 0))
    if '--out' in args:
        out = args[args.index('--out') + 1]
    classes = build(A, tails, drop)
    nv, cls, bits, onehot = encode(A, classes)
    f = open(out, 'w') if out else sys.stdout
    f.write(f"p cnf {nv} {len(cls)}\n")
    for c in cls:
        f.write(' '.join(map(str, c)) + ' 0\n')
    if out:
        f.close()
        json.dump({'A': A, 'classes': classes, 'bits': bits, 'onehot': onehot},
                  open(out + '.map', 'w'))


def decode(mapf, outf):
    m = json.load(open(mapf))
    vals = set()
    for line in open(outf):
        if line.startswith('v'):
            vals.update(int(z) for z in line.split()[1:] if int(z) > 0)
    res = []
    for k, (i, d, t) in enumerate(m['classes']):
        pos = sum(1 << j for j, b in enumerate(m['bits'][str(k)]) if b in vals)
        rho = [r for r, v in enumerate(m['onehot'][str(k)]) if v in vals][0]
        res.append((i, d, t, pos, rho))
    return m['A'], res


def check(A, res):
    """Exact check that the decoded system covers Z/2^A x Z/45."""
    for x2 in range(2 ** A):
        for x45 in range(45):
            if not any(x2 % (2 ** i) == pos and x45 % d == rho for (i, d, t, pos, rho) in res):
                return False, (x2, x45)
    return True, None


if __name__ == '__main__':
    if sys.argv[1] == 'decode':
        A, res = decode(sys.argv[2], sys.argv[3])
        print(check(A, res))
        for r in res:
            print(r)
    else:
        main()
