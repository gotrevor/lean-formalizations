"""Exact mirror of the Lean certificate `certBound` (Certificate.lean):
  Lm_inf + (EG_inf - delta + Eneg_N')/(1 - delta),
closed forms for pi, Lm, EG (product of 1-D geometric sums minus the finite exceptional set in [0,4]^3),
Eneg_N' = brute force over u2,u3 <= N' with the law of min(T,N') and G truncated to shapes in [0,N']^3."""
from fractions import Fraction as Fr
import certify_gen as cg

def capok(cap, e): return cap is None or e <= cap
def geo(l, cap, lo):
    if cap is None: return Fr(1, l**lo) * Fr(l, l-1)
    if cap < lo: return Fr(0)
    return (Fr(1, l**lo) - Fr(1, l**(cap+1))) * Fr(l, l-1)
def bad(K, drop, s):
    m = 2**s[0]*3**s[1]*5**s[2]; return m < K or m in drop
def cert(K, caps, drop, delta, Np, N0=4):
    cA, cB, cC = caps
    inc = lambda s: capok(cA, s[0]) and capok(cB, s[1]) and capok(cC, s[2])
    small = [(a,b,c) for a in range(N0+1) for b in range(N0+1) for c in range(N0+1)]
    exc = [s for s in small if inc(s) and bad(K, drop, s)]
    pi2 = geo(2, cA, 0) - sum(Fr(1, 2**a) for a,b,c in exc if b == 0 and c == 0)
    pi3 = geo(3, cB, 0) - sum(Fr(1, 3**b) for a,b,c in exc if a == 0 and c == 0)
    e2, e3 = 1/(1-pi2), 1/(1-pi3)
    q = lambda eta, l, e: Fr(1) if e == 0 else eta / l**e
    Lm = e2*geo(2, cA, 1) * e3*geo(3, cB, 1) - sum(q(e2,2,a)*q(e3,3,b) for a,b,c in exc if c == 0 and a >= 1 and b >= 1)
    EG = (1 + e2*geo(2, cA, 1)) * (1 + e3*geo(3, cB, 1)) * geo(5, cC, 1) - sum(Fr(1,5**c)*q(e2,2,a)*q(e3,3,b) for a,b,c in exc if c >= 1)
    law = lambda eta, l, N, t: q(eta,l,t) - q(eta,l,t+1) if t < N else q(eta,l,t)
    allowed = lambda s: inc(s) and not bad(K, drop, s)
    shapes = [(a,b,c) for a in range(Np+1) for b in range(Np+1) for c in range(1, Np+1) if allowed((a,b,c))]
    Eneg = Fr(0)
    for u2 in range(Np+1):
        for u3 in range(Np+1):
            G = sum(Fr(1, 5**c) for a,b,c in shapes if a <= u2 and b <= u3)
            Eneg += law(e2,2,Np,u2)*law(e3,3,Np,u3)*max(delta - G, 0)
    return Lm + (EG - delta + Eneg)/(1 - delta), (pi2, pi3, e2, e3)

n = None
cases = [("1.12", 10, (n,n,n), (), Fr(3,10)), ("25", 9, (n,n,1), (), Fr(2,5)), ("27", 9, (n,2,n), (), Fr(3,10)),
         ("32", 9, (4,n,n), (), Fr(3,10)), ("64", 9, (5,n,n), (), Fr(3,10)), ("81", 9, (n,3,n), (), Fr(3,10)),
         ("b4c2", 9, (n,4,2), (), Fr(7,25)), ("a6c2", 9, (6,n,2), (), Fr(7,25)), ("772", 9, (7,7,2), (), Fr(7,25)),
         ("644", 9, (6,4,4), (), Fr(187,625)), ("K8 inf22", 8, (n,2,2), (), Fr(7,25)), ("K8 8inf1", 8, (8,n,1), (), Fr(2,5))]
cases += [(f"drop{d}", 9, (n,n,n), (d,), None) for d in (9,10,12,15,16,18,20,30)]
for name, K, caps, drop, delta in cases:
    ref, dref = cg.run(K, {2: caps[0], 3: caps[1], 5: caps[2]}, 5, drop=drop)
    if delta is None: delta = dref
    out = []
    for Np in (3,4,5,6,8):
        v, _ = cert(K, caps, drop, delta, Np)
        out.append(f"N'={Np}:{'OK' if v < 1 else 'FAIL'} {float(v):.7f}")
    print(f"{name:9s} delta={delta} ref={ref}~{float(ref):.7f} | " + " ".join(out))
