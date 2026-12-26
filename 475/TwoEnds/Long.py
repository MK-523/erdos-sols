"""Bounded integer paths excluding one prescribed sum per long interval."""
from itertools import accumulate
from random import Random
from collections import Counter
rng = Random(475)
counts = Counter()

def order(U,m,k,avoid=None,Z=None):
    n,s=len(U),sum(U)
    assert len(set(U))==n and s>0 and n>2*k and k>=0
    if Z is None:Z=set(range(k+1))
    assert Z<=set(range(k+1))
    assert all(x and -m-s<=x<=m for x in U)
    if avoid is None:avoid={}
    assert avoid.get((0,0),0)!=s
    V=[[0],[s]]
    A=[[],[]]
    L=list(U)
    def good(z):return -m<=z<=m+s
    def cap(z,sign,L):return sum(good(z+sign*x) for x in L)
    def add(h,x):
        A[h].append(x)
        L.remove(x)
        V[h].append(V[h][-1]+(1-2*h)*x)
        assert good(V[h][-1])
    last=1
    age=[0,0]
    while len(A[0])+len(A[1])<2*k:
        h=1-last if len(A[1])==len(A[0]) else int(len(A[1])<len(A[0]))
        i,j=len(A[h]),len(A[1-h])
        assert i<=j<=i+2 and i<k and j<=k
        z=V[h][-1]
        sign=1-2*h
        N=len(L)
        assert age[h]<=3 and (age[h]!=3 or j==i+1)
        def targets(r):
            return {y-sign*avoid.get((t,r) if h else (r,t),0)
                    for t,y in enumerate(V[1-h]) if t+r in Z}
        F=targets(i+1)
        G=targets(i+2)

        fitting=[x for x in L if good(z+sign*x)]
        assert len(fitting)>=len(F)+len(G)+1
        pos=sum(x>0 for x in L)
        side=(2*pos<N) if 2*pos!=N else (fitting[0]>0)
        small=[x for x in L if (x>0)==side]
        b=max(small,key=abs,default=None)
        for x in fitting:
            y=z+sign*x
            if y in F:continue
            if i+1<k:
                R=[u for u in L if u!=x]
                if cap(y,sign,R)<(len(R)+1)//2:
                    assert b is not None and b!=x and good(y+sign*b)
                    if y+sign*b in G:
                        counts['second landing rejections']+=1
                        continue
                    add(h,x)
                    add(h,b)
                    counts['restorations']+=1
                    break
            add(h,x)
            break
        else:raise AssertionError('no candidate')
        age[h]=0
        last=h
        age[1-h]+=len(A[h])-i
        if len(A[h])<k:
            assert cap(V[h][-1],sign,L)>=(len(L)+1)//2
    mid=[]
    z=V[0][-1]
    while L:
        x=next((t for t in L if (t>0)==(z<=s)),L[0])
        z+=x
        mid.append(x)
        L.remove(x)
        assert good(z)
    assert z==V[1][-1]
    w=A[0]+mid+A[1][::-1]
    v=list(accumulate(w,initial=0))
    assert sorted(w)==sorted(U) and all(map(good,v))
    assert all(v[n-j]-v[i]!=avoid.get((i,j),0) for i in range(k+1) for j in range(k+1-i) if i+j in Z)
    counts['checked']+=1
    return w

def check_rotations():
    P=(4,5,9,10,11,13,14,15)
    Q=(1,2,3,6,7,8,16,17,18)
    def rotations(A):
        for B in [A,A[::-1]]:
            for i in range(len(B)):yield B[i:]+B[:i]
    def path(p,q,h,old):
        if not p and not q:return True
        if p and -15<=(z:=h+p[0])<=18 and z not in old:
            if path(p[1:],q,z,old|{z}):return True
        if q and -15<=(z:=h-q[0])<=18 and z not in old:
            if path(p,q[1:],z,old|{z}):return True
        return False
    assert not any(path(p,q,0,{0}) for p in rotations(P) for q in rotations(Q))
    w=(15,-2,-3,-18,14,-17,13,-16,11,10,9,-8,-7,-6,-1,5,4)
    assert sorted(w)==sorted(P+tuple(-x for x in Q))
    v=list(accumulate(w,initial=0))
    assert min(v)>=-15 and max(v)<=18 and len(v)==len(set(v)) and v[-1]==3
    print('288 pairs of sign orders excluded, alternate path checked')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    check_rotations()
    for _ in range(4500):
        m=rng.randint(20,170)
        n=rng.randint(14,min(90,2*m-1))
        U=rng.sample([i for i in range(-m,m+1) if i],n)
        s=sum(U)
        if s<0:U=[-x for x in U];s=-s
        if not s:continue
        U.sort(reverse=True)
        if rng.randrange(2):U.reverse()
        if rng.randrange(2) and s>m+1:U.append(-m-1)
        k=(len(U)-6)//3
        order(U,m,k)
        avoid={(i,j):rng.randint(-m,m) for i in range(k+1) for j in range(k+1-i) if i+j}
        order(U,m,k,avoid)
        k2=(len(U)-5)//2
        Z=set(range(k2,0,-2))
        order(U,m,k2,avoid,Z)
    for n in range(14,101):
        k=(n-6)//3
        g=n-k
        X=list(range(1,g))
        a=sum(X)
        U=X+[-a]+list(range(a+1,a+k+1))
        rng.shuffle(U)
        w=order(U,a+k,k)
        assert len(set(accumulate(w,initial=0)))==n+1
    for g in range(8,120,2):
        if g%5==0:continue
        k=g-5
        a=pow(-5,-1,g)
        # Distinct nonzero labels, all congruent to a modulo g.
        def make(t,total,h):
            W=[a+g*(h+i) for i in range(t-1)]
            W.append(total-sum(W))
            return W
        U=make(g,0,1)+make(k,1,3*g)
        assert len(set(U))==len(U) and all(x%g==a for x in U)
        m=max(max(U),-min(U)-1)
        rng.shuffle(U)
        w=order(U,m,k,None,{k})
        assert len(set(accumulate(w,initial=0)))==len(U)+1
    print(dict(counts))

