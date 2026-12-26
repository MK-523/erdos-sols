"""Exhaust the disjoint-minimal-cycle criterion in a small integer box."""
from itertools import accumulate
from collections import Counter
from Short import bounded

def main():
    if not __debug__:
        raise RuntimeError("Use assertions")
    labels = list(range(-8,0))+list(range(1,9))
    def word(mask):
        return [v for i,v in enumerate(labels) if mask>>i & 1]
    minimal=[]
    counts=Counter()
    for mask in range(1,1<<len(labels)):
        U=word(mask)
        total=sum(U)
        if total==0 and not any(mask & a==a for a in minimal):
            minimal.append(mask)
        if total<=0:
            continue
        counts["positive sums"]+=1
        C=[a for a in minimal if mask & a==a]
        active=0
        for a in C:
            active |= a
        T=word(mask ^ active)
        if not T:
            continue
        m=max(max(U),-min(U)-total)
        M,W=m+total,2*m+total
        L,R=[],[]
        if sum(a.bit_count() for a in C)==active.bit_count():
            counts["disjoint"]+=1
            counts["disjoint, two or more"]+=len(C)>=2
            counts["disjoint, H=n-1"]+=len(T)==1 and bool(C)
            for a in C:
                D=word(a)
                x=max(D)
                D.remove(x)
                if sum(R)<=0:
                    R.append(x)
                    L.extend(D)
                else:
                    L.append(x)
                    R.extend(D)
            assert abs(sum(R))<=m
        else:
            components=[]
            for a in C:
                rest=[]
                for b in components:
                    if a & b:
                        a |= b
                    else:
                        rest.append(b)
                components=rest+[a]
            cap=W-abs(sum(T))
            if any(sum(map(abs,word(b)))>cap for b in components):
                continue
            counts["overlap, sign split"]+=1
            for b in components:
                pos=[x for x in word(b) if x>0]
                neg=[x for x in word(b) if x<0]
                if sum(L)>sum(R):
                    pos,neg=neg,pos
                L.extend(pos)
                R.extend(neg)
            assert abs(sum(L)-sum(R))<=cap
        z=m
        result=[]
        for group in (L,T,R):
            result.extend(bounded(group,z,M,W))
            z+=sum(group)
        h=list(accumulate(result,initial=0))
        assert sorted(result)==U and h[-1]==total
        assert -m<=min(h) and max(h)<=M and len(set(h))==len(h)
        counts["orders"]+=1
    print(dict(sorted(counts.items())))

if __name__=="__main__":
    main()

