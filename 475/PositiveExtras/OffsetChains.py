"""Order constructor and verification examples for OffsetChains.md. Python 3."""
from itertools import accumulate,product
from random import Random


def order(M, E, v, z, b, c, low=()):
    """b,c are offsets. low is the set of actual magnitudes strictly below M-v."""
    b,c,E,low=map(sorted,(b,c,E,low))
    s=sum(E)
    assert 1<=min(E) and len(E)==len(set(E))
    assert 0<s<v<M and len(b)>=2 and len(c)%2==0
    p=b[0];A=s-p;B=b[-1];q=A-B
    J=[0,A,z]+b+c
    assert len(J)==len(set(J)) and 0<p<B<A and 0<z and max(J)<=v
    assert not c or c[0]>max(s,z)
    x=p+sum(r-l for l,r in zip(c[::2],c[1::2]))
    D=sum(r-l for r,l in zip(b[::-2],b[-2::-2]))
    assert x+p+D==A and z>p+max(x,B) and max(E)>x
    if len(b)>2:assert z+q-b[1-len(b)%2]<=s
    assert A+z<=v
    if c:assert p+c[-1]<=v
    j=p
    for hi,lo in zip(c[::-2],c[-2::-2]):
        assert j+hi!=A+z
        j+=hi-lo
    assert all(0<t<M-v for t in low)
    T=low+[M-i for i in J]
    assert len(T)==len(set(T)) and set(T).isdisjoint(E)
    W=[t if j%2==0 else -t for j,t in enumerate(low[::-1])]
    R=[-t for t in W]+[M]+W[::-1]
    R.append(p-M)
    for hi,lo in zip(c[::-2],c[-2::-2]):R.extend([hi-M,M-lo])
    R+= [-M]+E+[M-A]
    for hi,lo in zip(b[::-2],b[-2::-2]):R.extend([hi-M,M-lo])
    R.extend([z-M,M-B])
    F=b[1-len(b)%2:-1]
    for lo,hi in zip(F[::2],F[1::2]):R.extend([M-lo,hi-M])
    R.append(M-z)
    for lo,hi in zip(c[::2],c[1::2]):R.extend([lo-M,M-hi])
    R.append(A-M)
    V=list(accumulate(R,initial=0))
    assert sorted(R)==sorted(T+[-t for t in T]+E)
    assert V[-1]==s and len(set(V))==len(V) and min(V)>=-M and max(V)<=M+s
    return R


def dense(M,E,low=(),patterns=None):
    s=sum(E)
    assert M>=3*s and s>=4
    x=(s-1)//2
    k=s+2*x-2
    if patterns is None:patterns=[0]*((s-2)//6)
    assert len(patterns)==(s-2)//6
    b=list(range(1,(s-2)%6+1))
    for j,r in enumerate(patterns):
        b.extend((s-2)%6+6*j+y for y in ((1,2,3,4,5,6),(1,2,4,6),(1,3,5,6))[r])
    return order(M,E,2*s-1,s,b,range(s+1,k+1),low)


def odd_first(M,s,v,z,b,c,g,low=()):
    g=sorted(g)
    assert min(g)>0 and len(g)%2==1 and len(g)==len(set(g)) and len(b)%2==0
    p=g[-1]+sum(r-l for l,r in zip(g[::2],g[1::2]))
    assert p==min(b)
    W=order(M,[s],v,z,b,c,low)
    G=[]
    for lo,hi in zip(g[::2],g[1::2]):G.extend([hi-M,M-lo])
    G.append(g[-1]-M)
    R=[]
    for w in W:
        if w==p-M:R.extend(G)
        elif w==M-p:R.extend(-j for j in G[::-1])
        else:R.append(w)
    T=([M-j for j in [0,z,s-p]+g+list(c)+sorted(b)[1:]]+list(low))
    V=list(accumulate(R,initial=0))
    assert sorted(R)==sorted(T+[-t for t in T]+[s])
    assert V[-1]==s and len(set(V))==len(V) and min(V)>=-M and max(V)<=M+s
    return R


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use standard Python without -O')
    rng=Random(475)
    count=0
    for s in range(4,400):
        M=4*s
        dense(M,[s])
        dense(M,[s],[i for i in range(1,M-2*s+1) if i!=s])
        dense(M,[s-1,1],[i for i in range(2,M-2*s+1) if i!=s-1 and rng.randrange(2)])
        count+=3
    print('Solid top runs:',count,flush=True)
    count=0
    for s in range(4,42):
        for patt in product(range(3),repeat=(s-2)//6):
            dense(4*s,[s],patterns=patt)
            count+=1
    print('All stated omission patterns for 4 <= s <= 41:',count,flush=True)
    count=0
    diff=0
    for _ in range(1000):
        s=rng.randint(10,200)
        p=rng.randint(1,s//5)
        A=s-p
        B=A-rng.randint(1,p)
        b=[p]+[r for r in range(p+1,B) if rng.randrange(4)==0]+[B]
        D=sum(r-l for r,l in zip(b[::-2],b[-2::-2]))
        x=A-p-D
        if x<p:continue
        bound=s+b[1-len(b)%2]-(A-B) if len(b)>2 else 2*s
        z=rng.randint(1+p+max(x,B),bound)
        if z==A:continue
        c=[];rem=x-p
        # Arbitrary large gaps between pairs. Use a starting offset above A+z.
        j=A+z
        while rem:
            j+=rng.randint(1,s)
            gap=rng.randint(1,rem)
            c.extend([j,j+gap])
            j+=gap;rem-=gap
        v=max(A+z,p+j)
        M=v+3*s
        low=[t for t in rng.sample(range(1,3*s),20) if t!=s]
        order(M,[s],v,z,b,c,low)
        count+=1
        diff+=z!=s
    print('Irregular inputs:',count,'with z different from s:',diff)

    for _ in range(500):
        g=sorted(rng.sample(range(1,150),2*rng.randint(1,50)+1))
        p=g[-1]+sum(r-l for l,r in zip(g[::2],g[1::2]))
        r=rng.randint(1,10)
        x=p+r
        s=3*p+r+rng.randint(1,100)
        b=[p,s-p-x]
        c=[3*s,3*s+r]
        odd_first(10*s,s,5*s,s,b,c,g,[1,4,5*s-1])
    print('Expanded odd lists:',500)
