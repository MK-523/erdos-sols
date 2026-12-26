"""Construct the descending merge from Sweep.md for numbered cases 1 and 2."""
from itertools import accumulate,combinations
from collections import Counter
counts=Counter()
def merge(m,A,B,E):
    n=len(A)
    assert n==len(B)>0
    C=sum(E)
    D=list(accumulate((b-a for a,b in zip(A,B)),initial=0))
    d=D[-1]
    s=C-d
    assert s>0 and all(a<b for a,b in zip(A,B))
    assert len(set(A+E))==n+len(E) and len(set(B))==n
    assert sorted(A)==A and sorted(B)==B
    assert D[-1]<B[0] and A[-1]!=s and max(A+E)<=m and max(B)<=m+s
    safe=min(E)>d
    reserve=None if safe else next(x for x in E if d<x<B[0])
    H=[D[i]+b for i,b in enumerate(B)]
    X=[[-b,a] for a,b in zip(A,B)]
    free=[x for x in E if x!=reserve]
    T=C
    lead=[]
    neg=set()
    i=n-1
    while i>=0 and T>0:
        assert H[i]!=T
        if T>H[i]:
            y=next(y for y in free if T-y!=H[i])
            free.remove(y)
            lead.append(y)
            T-=y
        elif i==0 or H[i-1]!=T:
            i-=1
        else:
            j=i-1
            a,b,c,f=A[j],B[j],A[i],B[i]
            if b!=c:
                X[i],X[j]=X[j],X[i]
                counts['swap']+=1
            else:
                assert safe and s+2*d<=m
                L=D[j+1]-b
                if L not in neg:
                    X[j],X[i]=[a,-b],[-f,c]
                    neg.add(L)
                    counts['repair 1']+=1
                else:
                    L=D[i+1]-b
                    assert L not in neg
                    X[j],X[i]=[-f,c],[a,-b]
                    neg.add(L)
                    counts['repair 2']+=1
                assert d-m<=L<0
            i-=2
    lead+=free
    if reserve is not None:lead.append(reserve)
    w=lead+[x for z in X for x in z]
    v=list(accumulate(w,initial=0))
    assert len(v)==len(set(v)) and -m<=min(v) and max(v)<=m+s and v[-1]==s
    assert sorted(w)==sorted(A+E+[-x for x in B])
    counts['orders']+=1
    return w

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use Python without -O')
    w=merge(47,[30,31,34,36],[31,34,36,37],[9,13,18])
    assert w==[9,13,18,-34,31,30,-31,34,-36,-37,36]
    m=10
    for n in [1,2,3,4]:
        for A in combinations(range(1,m+1),n):
            for B in combinations(range(1,m+3),n):
                if not all(a<b for a,b in zip(A,B)):continue
                D=list(accumulate((b-a for a,b in zip(A,B)),initial=0))
                d=D[-1]
                if d>=B[0]:continue
                for r in [1,2,3]:
                    for E in combinations(sorted(set(range(1,m+1))-set(A)),r):
                        C=sum(E)
                        s=C-d
                        if s<=0 or s==A[-1] or B[-1]>m+s:continue
                        if min(E)<=d and not any(d<x<B[0] for x in E):continue
                        if not (min(E)>d and s+2*d<=m) and any(B[j]==A[j+1] and D[j]+B[j]<=C for j in range(n-1)):continue
                        merge(m,list(A),list(B),list(E))
    print(dict(counts))
