"""CNF for: a distinct covering with all moduli d | 2^A 3^B 5^C, d >= K (every modulus used, WLOG:
adding a class never uncovers a point).  One-hot residue x[d][r], exactly-one per modulus (sequential
AMO), one covering clause per point of Z/L.  Translation symmetry: residue of the smallest modulus
fixed to 0.  Usage: python3 cover_sat.py K A B C > out.cnf ; decode with --decode model.txt"""
import sys

def divisors(A, B, C):
    return sorted(2**a * 3**b * 5**c for a in range(A + 1) for b in range(B + 1) for c in range(C + 1))

def build(K, A, B, C):
    L = 2**A * 3**B * 5**C
    mods = [d for d in divisors(A, B, C) if d >= K]
    nv = 0; var = {}
    for d in mods:
        var[d] = list(range(nv + 1, nv + d + 1)); nv += d
    cls = []
    for d in mods:
        xs = var[d]
        cls.append(xs[:])
        # sequential AMO
        s = list(range(nv + 1, nv + d)); nv += d - 1
        cls.append([-xs[0], s[0]])
        for i in range(1, d - 1):
            cls.append([-xs[i], s[i]]); cls.append([-s[i - 1], s[i]]); cls.append([-xs[i], -s[i - 1]])
        cls.append([-xs[d - 1], -s[d - 2]])
    cls.append([var[mods[0]][0]])
    for n in range(L):
        cls.append([var[d][n % d] for d in mods])
    return L, mods, var, nv, cls

if __name__ == '__main__':
    K, A, B, C = map(int, sys.argv[1:5])
    L, mods, var, nv, cls = build(K, A, B, C)
    if '--decode' in sys.argv:
        model = set()
        for line in open(sys.argv[sys.argv.index('--decode') + 1]):
            if line.startswith('v'):
                model |= {int(t) for t in line.split()[1:] if int(t) > 0}
        sol = {d: next(r for r in range(d) if var[d][r] in model) for d in mods}
        unc = [n for n in range(L) if all(n % d != sol[d] for d in mods)]
        print('L', L, 'moduli', len(mods), 'uncovered', len(unc))
        print(sorted(sol.items()))
    else:
        print('p cnf', nv, len(cls))
        out = sys.stdout
        for c in cls:
            out.write(' '.join(map(str, c)) + ' 0\n')
