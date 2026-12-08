"""Lap 11: rationalize the leaf certificates of dag.json, re-check every entry with an exact Python
mirror of `entryOK` (Problem2GameDefs.lean), and emit the Lean certificate chunks.

usage: python3 -I emit.py dag.json OUTDIR CHUNK
Writes OUTDIR/Problem2Cert{n}.lean (entries checked by decide +kernel, importing only the Defs) and
OUTDIR/Problem2Assemble.lean (Sem for every entry, in post-order)."""
import json, sys, math
from fractions import Fraction as F

FAMS = [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]
def i0(f): return 3 if f == (0, 0) else (1 if f in ((1, 0), (0, 1)) else 0)
def famsAt(k): return [f for f in FAMS if i0(f) <= k]
def row(W, u): return W[u] if u < len(W) else 0
def memB(W, u, v): return (row(W, u) >> v) & 1 == 1
def cmask(f, b): return (31 if b == 0 else 0) if f[1] == 0 else ((1 << b) if b < 5 else 0)
def rmPt(f, a, b, W):
    return [(row(W, u) ^ (row(W, u) & cmask(f, b))) if u % 3 ** f[0] == a else row(W, u) for u in range(9)]
def meets(f, a, b, W): return any(u % 3 ** f[0] == a and (row(W, u) & cmask(f, b)) != 0 for u in range(9))
def getD(L, i, d): return L[i] if i < len(L) else d
def kids(T, f):
    out = []
    for i in range(len(T)):
        if getD(T, i, []) in T[:i]: continue
        for a in range(3 ** f[0]):
            for b in range(5 ** f[1]):
                if meets(f, a, b, getD(T, i, [])):
                    out.append([rmPt(f, a, b, W) if j == i else W for j, W in enumerate(T)])
    return out
def dbl(T): return [W for W in T for _ in (0, 1)]
def colImg(tau, x):
    o = 0
    for v in range(5):
        if (x >> v) & 1: o |= 2 ** getD(tau, v, 0)
    return o
def img(r, tau, W): return [colImg(tau, row(W, getD(r, u, 0))) for u in range(9)]
def symOK(s, r, tau):
    return (all(getD(r, u, 0) < 9 and getD(s, getD(r, u, 0), 0) == u for u in range(9)) and
            all(getD(s, u, 0) % 3 == getD(s, u % 3, 0) % 3 for u in range(9)) and
            all(getD(tau, v, 0) < 5 for v in range(5)))
def subPt(A, B): return all((row(A, u) & row(B, u)) == row(A, u) for u in range(9))
def embOK(E, T, g):
    return (len(g) == len(E) and len(set(g)) == len(g) and
            all(getD(g, j, 0) < len(T) and subPt(getD(E, j, []), getD(T, getD(g, j, 0), [])) for j in range(len(E))))
def justOK(refs, k, rem, C, j):
    if not j[0] < len(refs): return False
    kk, rr, E = getD(refs, j[0], (0, [], []))
    s, r, tau, g = j[1], j[2], j[3], j[4]
    return kk == k and rr == rem and symOK(s, r, tau) and embOK(E, [img(r, tau, W) for W in C], g)
def zw(T, ys, i, u, v):
    return (getD(getD(ys, i, []), u * 5 + v, 0)) if memB(getD(T, i, []), u, v) else 0
def tot(T, ys): return sum(zw(T, ys, i, u, v) for i in range(len(T)) for u in range(9) for v in range(5))
def clsW(T, ys, i, f, a, b):
    return sum(zw(T, ys, i, a + 3 ** f[0] * j, b + 5 ** f[1] * l)
               for j in range(9 // 3 ** f[0]) for l in range(5 // 5 ** f[1]))
def sMax(T, ys, f):
    return max([clsW(T, ys, i, f, a, b) for i in range(len(T)) for a in range(3 ** f[0]) for b in range(5 ** f[1])] + [0])
def cap4(k, rem, f): return 4 * (1 if f in rem else 0) + 2 ** (3 - max(1, i0(f) - k))
def leafOK(k, T, rem, ys):
    t = tot(T, ys)
    return all(f in FAMS for f in rem) and 0 < t and sum(sMax(T, ys, f) * cap4(k, rem, f) for f in FAMS) <= 4 * t

def rationalize(k, T, rem, yf):
    for lim in (10 ** 4, 10 ** 6, 10 ** 8, 10 ** 10):
        yq = [[max(F(0), F(x).limit_denominator(lim)) for x in p] for p in yf]
        L = 1
        for p in yq:
            for x in p: L = L * x.denominator // math.gcd(L, x.denominator)
        ys = [[int(x * L) for x in p] for p in yq]
        if leafOK(k, T, rem, ys):
            g = 0
            for p in ys:
                for x in p: g = math.gcd(g, x)
            return [[x // g for x in p] for p in ys]
    raise SystemExit('leaf rationalization failed')

def main():
    dag = json.load(open(sys.argv[1])); out = sys.argv[2]; CH = int(sys.argv[3])
    ents = []
    for e in dag:
        e['rem'] = [tuple(f) for f in e['rem']]
        ents.append(e)
    def ref(ci): e = ents[ci]; return (e['k'], e['rem'], e['T'])
    nk = 0
    for n, e in enumerate(ents):
        k, rem, T, c = e['k'], e['rem'], e['T'], e['cert']
        refs = [ref(ci) for ci in e['refs']]
        assert all(ci < n for ci in e['refs'])
        if c['type'] == 'leaf':
            c['ys'] = rationalize(k, T, rem, c['y'])
            ok = leafOK(k, T, rem, c['ys'])
        elif c['type'] == 'br':
            f, rem2 = rem[0], rem[1:]
            K = kids(T, f); nk += len(K)
            ok = len(c['js']) > 0 and len(K) == len(c['js']) and all(justOK(refs, k, rem2, C, j) for C, j in zip(K, c['js']))
        else:
            ok = len(rem) == 0 and justOK(refs, k + 1, famsAt(k + 1), dbl(T), c['j'])
        if not ok: raise SystemExit(f'entry {n} FAILS the mirror check')
    root = ents[-1]
    assert root['k'] == 0 and root['rem'] == famsAt(0) and root['T'] == [[31] * 9]
    print('mirror check OK:', len(ents), 'entries,', nk, 'kids')
    # emit
    def lst(x): return '[' + ', '.join(lst(y) if isinstance(y, (list, tuple)) else str(y) for y in x) + ']'
    def fam(f): return f'({f[0]}, {f[1]})'
    def rem_s(rem): return '[' + ', '.join(fam(f) for f in rem) + ']'
    def just(j): return f'({j[0]}, {lst(j[1])}, {lst(j[2])}, {lst(j[3])}, {lst(j[4])})'
    def cert_s(c):
        if c['type'] == 'leaf': return f'.leaf {lst(c["ys"])}'
        if c['type'] == 'br': return '.br [' + ', '.join(just(j) for j in c['js']) + ']'
        return f'.nx {just(c["j"])}'
    def refs_s(e): return '[' + ', '.join(f'({ents[ci]["k"]}, {rem_s(ents[ci]["rem"])}, st{ci})' for ci in e['refs']) + ']'
    nchunks = (len(ents) + CH - 1) // CH
    hdr = ('/-\nCopyright (c) 2026 Trevor Morris. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Trevor Morris\n-/\n')
    # states file
    with open(f'{out}/Problem2States.lean', 'w') as fh:
        fh.write(hdr + 'import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2GameDefs\n\n')
        fh.write('/-! States of the Problem 2 certificate DAG (generated by `scripts/covering-smooth235/p2/emit.py`; do not edit). -/\n\n')
        fh.write('namespace LeanFormalizations.CoveringSmooth235.P2Game\n\n')
        for n, e in enumerate(ents): fh.write(f'def st{n} : St := {lst(e["T"])}\n')
        fh.write('\nend LeanFormalizations.CoveringSmooth235.P2Game\n')
    for ch in range(nchunks):
        with open(f'{out}/Problem2Cert{ch}.lean', 'w') as fh:
            fh.write(hdr + 'import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2States\n\n')
            fh.write('/-! Certificate chunk (generated by `scripts/covering-smooth235/p2/emit.py`; do not edit). -/\n\n')
            fh.write('namespace LeanFormalizations.CoveringSmooth235.P2Game\n\n')
            for n in range(ch * CH, min(len(ents), (ch + 1) * CH)):
                e = ents[n]
                fh.write(f'theorem ok{n} : entryOK {refs_s(e)} {e["k"]} {rem_s(e["rem"])} st{n}\n    ({cert_s(e["cert"])}) = true := by\n  decide +kernel\n\n')
            fh.write('end LeanFormalizations.CoveringSmooth235.P2Game\n')
    with open(f'{out}/Problem2Assemble.lean', 'w') as fh:
        fh.write(hdr + 'import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2Game\n')
        for ch in range(nchunks): fh.write(f'import LeanFormalizations.Combinatorics.CoveringSmooth235.Problem2Cert{ch}\n')
        fh.write('\n/-! Assembly of the Problem 2 certificate DAG (generated by `scripts/covering-smooth235/p2/emit.py`; do not edit). -/\n\n')
        fh.write('namespace LeanFormalizations.CoveringSmooth235.P2Game\n\n')
        for n, e in enumerate(ents):
            prf = 'allSem_nil'
            for ci in reversed(e['refs']): prf = f'(allSem_cons sem{ci} {prf})'
            fh.write(f'theorem sem{n} : Sem {e["k"]} st{n} {rem_s(e["rem"])} := sem_of_entryOK _ {prf} _ _ _ _ ok{n}\n')
        fh.write(f'\n/-- The root of the DAG: the start state (level `0`, one full point, families `9, 15, 45`). -/\n')
        fh.write(f'theorem sem_root : Sem 0 [[31, 31, 31, 31, 31, 31, 31, 31, 31]] (famsAt 0) := sem{len(ents) - 1}\n')
        fh.write('\nend LeanFormalizations.CoveringSmooth235.P2Game\n')
    print('emitted', nchunks, 'chunks')

main()
