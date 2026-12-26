"""Exhaustive small checks of the marked-height and one-size conclusions."""
from functools import lru_cache
from itertools import accumulate
from collections import Counter

def avoid(U,m,s,F,simple=False):
    n=len(U)
    @lru_cache(None)
    def go(mask,z,seen):
        j=mask.bit_count()
        if j==n:return ()
        for i,x in enumerate(U):
            if mask>>i&1:continue
            h=z+x
            if not -m<=h<=m+s or h==F[j]:continue
            if simple and seen>>(h+m)&1:continue
            w=go(mask|1<<i,h,seen|1<<(h+m) if simple else 0)
            if w is not None:return (x,)+w
        return None
    return go(0,0,(1<<m) if simple else 0)

def marks(U,m,s,stats):
    # If some completion of F defeats every path, it must mark a vertex
    # on this witness at one of the still unassigned proper ranks.
    @lru_cache(None)
    def branch(F):
        stats['partial marking checks']+=1
        w=avoid(U,m,s,F)
        assert w is not None,(m,s,U,F)
        for i,z in enumerate(accumulate(w[:-1])):
            if F[i] is None:branch(F[:i]+(z,)+F[i+1:])
    branch((None,)*len(U))

def inputs(m,s):
    A=tuple(range(-m-s,0))+tuple(range(1,m+1))
    for mask in range(1,1<<len(A)):
        yield tuple(x for i,x in enumerate(A) if mask>>i&1)

def sizes(U):
    reach={0:1}
    for x in U:
        for z,t in list(reach.items()):reach[z+x]=reach.get(z+x,0)|(t<<1)
    return (reach[0]>>1).bit_count()

def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    stats=Counter()
    for m in range(1,5):
        for s in range(1,4):
            for U in inputs(m,s):
                if 4<=len(U)<=6 and 0<=sum(U)<=m+s:
                    marks(U,m,s,stats)
                    stats['marked inputs']+=1
    assert avoid((3,4,-5),4,2,(3,-1,None)) is None
    for m in range(1,9):
        for s in range(1,18-2*m+1):
            for U in inputs(m,s):
                if sum(U)!=s or sizes(U)!=1:continue
                w=avoid(U,m,s,(None,)*len(U),True)
                assert w and sorted(w)==sorted(U)
                heights=list(accumulate(w,initial=0))
                assert -m<=min(heights) and max(heights)<=m+s and len(set(heights))==len(w)+1
                stats['one-size inputs']+=1
    print(dict(stats))
if __name__=='__main__': main()

