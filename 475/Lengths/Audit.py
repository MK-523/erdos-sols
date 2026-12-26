"""Exhaustive identities for cut swaps and finite exercises of the large-step argument."""
from itertools import combinations, permutations,accumulate
from collections import defaultdict,Counter
from bisect import bisect_left
from random import Random
from Small import verify,constants

rng=Random(47531)
stats=Counter()

def swaps():
    for n in range(5,45):
        for i in range(n):
            for j in range(i+2,min(n,i+n-2)+1):
                for l,r in [(0,1),(1,0),(1,1)]:
                    S=[int(i<=k<j) for k in range(n)]
                    for c in ([i] if l else [])+([j] if r else []):
                        S[c-1],S[c%n]=S[c%n],S[c-1]
                    assert sum(x!=S[k-1] for k,x in enumerate(S))>=4
                    stats["circle checks"]+=1

def walk(P,B,s):
    # Every negative follows the first positive prefix that crosses its threshold.
    path=[]
    v=[(0,0)]
    z=j=0
    for i,x in enumerate(P,1):
        assert z<=s
        path.append(x); z+=x; v.append((i,j))
        while z>s:
            path.append(-B[j]); z-=B[j]; j+=1; v.append((i,j))
    assert j==len(B) and z==s
    return path,v

def comparisons(P,B,R,L,m):
    # P uses None for the reserved slots. Count all pairs realized by at least one order.
    a=min(R)
    assert min(R)>0 and len(R)*(max(R)-a)<a
    s=sum(R)+sum(x for x in P if x)-sum(B)
    assert s>0
    x0=list(accumulate((x or a for x in P),initial=0))
    rc=list(accumulate((int(x is None) for x in P),initial=0))
    Y=list(accumulate(B,initial=0))
    T=[s+y for y in Y[:-1]]
    tests=set()
    U=[x for x in P if x]+R+[-b for b in B]
    replay=[]
    ranks=defaultdict(set)
    for O in permutations(R):
        it=iter(O)
        W,V=walk([x or next(it) for x in P],B,s)
        assert min(accumulate(W))>=-m and max(accumulate(W))<=m+s
        for i,(u,j) in enumerate(V):
            assert bisect_left(T,x0[u]-m)<=j<=bisect_left(T,x0[u]+m)
            ranks[i].add((u,j))
            for d in L:
                if i<d:continue
                p,q=V[i-d]
                target=Y[j]-Y[q]-(x0[u]-rc[u]*a)+(x0[p]-rc[p]*a)
                if 0<rc[u]-rc[p]<len(R):
                    tests.add((rc[p],rc[u],target))
                else:assert sum(W[i-d:i])
        replay.append((O,W))
    for vs in ranks.values():
        assert len(vs)<=4
        assert max(rc[u] for u,j in vs)-min(rc[u] for u,j in vs)<=1
        stats['rank checks']+=1
    passing=0
    for O,W in replay:
        if all(sum(O[i:j])!=z for i,j,z in tests):
            verify(W,U,m,s,L)
            passing+=1
    stats['orders enumerated']+=len(replay)
    stats['comparisons']+=len(tests)
    stats['accepted orders']+=passing
    assert passing

def examples():
    R=list(range(36,42))
    P=[None]*3+[5]+[None]*3
    for j in range(36):
        B=sorted(rng.sample(range(15,44),7))
        if sum(B)>=sum(R)+5:continue
        comparisons(P,B,R,{2,4,7,9,11},45)

def coefficients():
    for t in list(range(1,501))+[10**500]:
        K,H,D,h,n=constants(t)
        c=2*t*(2*H+3)
        assert H>2+2*K+max(14*t,6*(t+1))
        assert D>=max(16*t*(3*H+2),2+2*c+t*(3*H+1))
        assert h>=c*(2+t*(3*H+1))+2
        assert h>=4096*D**2 and h>=2*H+2
        assert n==2*H+H*H+3*H*h*h+1 and n>=H+K+2
        assert (h//4-6*D)*(h//4-6*D-1)*64>=h*h
    print('n threshold at t=1',constants(1)[-1])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    coefficients()
    swaps()
    examples()
    print(dict(stats))


