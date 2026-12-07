#!/usr/bin/env -S uv run --quiet --with numba --with numpy python3
"""Which letter precedes a far maximal run of period q and length >= 3q - 1?  Counts by q over
random starts (n = 10, 20, 40, 80; 30,000 each) and the ladder starts.  Observed: necklace periods
(4, 21, 114, 621) always after a 3; non-necklace periods (2, 3, 6, 7, 10) always after a 2.
Lean: `NecklaceRunEntry` (Support.lean)."""
import sys; 
import numpy as np
from numba import njit
from ladder_next import run
@njit(cache=True)
def scan(V,L,n,cnt):
    for q in range(1,L//3+1):
        i=0
        while i+q<L:
            if V[i]==V[i+q]:
                j=i
                while j+q<L and V[j]==V[j+q]: j+=1
                l=j-i+q; s=i; i=j+1
                if l>=3*q-1 and s>=1 and s>=n:
                    qq=min(q,20)
                    cnt[qq, V[s-1]-2]+=1
            else: i+=1
if __name__ == '__main__':
    cnt=np.zeros((21,2),np.int64)
    rng=np.random.default_rng(7)
    for N in [10,20,40,80]:
        for _ in range(30000):
            s=rng.integers(2,4,N).astype(np.int64); L,V=run(s,4000)
            if V[L-1]>=4: L-=1
            scan(V,L,N,cnt)
    for f in sys.argv[1:]:  # optional extra start words, one per file
        s=np.array([int(c) for c in open(f).read().strip()],np.int64); L,V=run(s,8000); scan(V,L,len(s),cnt)
    for q in range(1,21):
        if cnt[q].sum(): print(f'q={q}{"+" if q==20 else ""}: preceded by 2: {cnt[q,0]}, by 3: {cnt[q,1]}')
