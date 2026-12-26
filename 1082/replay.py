"""Second numerical replay of the integral-degree certificates.

Only mixture(), a heuristic for selecting a rational weight, is shared
with the first local verifier. Every proposed minorant is checked here.
Requires Python 3.10 or later. Run without -O.
"""
import ast
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations_with_replacement
from check_integer import mixture

S=10**8
J=10**6
pairs=list(combinations_with_replacement(range(3),2))
products={}
for u,i in enumerate(pairs):
    for v,j in enumerate(pairs):
        products.setdefault(tuple(sorted(i+j)),[]).append((u,v))
assert len(products)==15

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def poly(row,high,j,w,s,pt):
    """Compute homogeneous forms scaled by S*J^2*t, where t is the t0 numerator."""
    t,T,Z,h,a,b,c,e,f,G,k,eta=row
    x,y,r=pt
    p=x+y-r
    q=y-x
    lam=4*x-2*r
    K=J**2
    W=G*w*(K//S)
    V=G*(S-w)*s*(K//S)
    A=q**2*S*K*t+W*(r*r*t+S*p*p)
    B=t*(K*(a*r*r+b*lam*r+c*lam**2+e*p*r+f*p*lam)
        +(6*W-V)*r*r-eta*(2*j*J*(q*q-r*r-2*p*r)-j*j*r*r))
    D=t*((9*W-3*V-h*K)*r*r+16*k*K*(x-r)**2*int(high))
    return A,B,D

def quartic(row,high,j,w,s,V):
    assert 0<=w<=S and s in (-1,0,1) and j>=0
    def values(pt):
        return poly(row,high,j,w,s,pt)
    diag=list(map(values,V))
    coeff=[]
    for i,k in pairs:
        if i==k:
            coeff.append(diag[i])
        else:
            # The coefficient of u_i u_k follows by evaluating at e_i+e_k.
            mid=values(add(V[i],V[k]))
            coeff.append(tuple(a-b-c for a,b,c in zip(mid,diag[i],diag[k])))
    A,B,D=zip(*coeff)
    if min(D)<0:
        return False
    R=[max(b,0) for b in B]
    for entries in products.values():
        if sum(4*A[i]*D[k]-R[i]*R[k] for i,k in entries)<0:
            return False
    return True

def leaf(row,high,V):
    center=add(V[0],add(V[1],V[2]))
    x,y,r=center
    assert r>0
    j=max(0,(J*((y-x)**2-r*r-2*(x+y-r)*r)+r*r//2)//(r*r))
    if quartic(row,high,j,S,0,V):
        return True
    w,s=mixture(row,center)
    if w<S and quartic(row,high,j,w,s,V):
        return True
    return j>0 and (quartic(row,high,0,S,0,V) or quartic(row,high,0,w,s,V))

def local(row):
    t,T,Z,h,a,b,c,e,f,G,k,eta=row
    assert Z>=S and k>=0 and eta>=0 and G>S and 9*G>=h
    ends=[0,S]
    while ends[-1]<Z:
        ends.append(min(Z,3*ends[-1]))
    tot=0
    for L,R in zip(ends,ends[1:]):
        stack=[(((L,0,S),(R,0,S),(0,R,0)),0)]
        while stack:
            V,d=stack.pop()
            if leaf(row,L>=S,V):
                tot+=1
                continue
            assert d<28,(row,V)
            a,b,c=V
            ab,ac,bc=add(a,b),add(a,c),add(b,c)
            for child in [(add(a,a),ab,ac),(ab,add(b,b),bc),
                          (ac,bc,add(c,c)),(ab,ac,bc)]:
                stack.append((child,d+1))
    return tot

def replay(name,C,N,d,start=101):
    rows=Path(__file__).with_name(name).read_text().splitlines()
    cover={n:[] for n in range(start,N+1)}
    count=0
    for line in rows:
        record=ast.literal_eval(line)
        assert len(record)==15 and all(type(i) is int for i in record)
        l,r,*raw=record
        A,t0,T,Z,h,a,b,c,e,f,G,k,eta=(F(v,S) for v in raw)
        assert A>=0 and start<=l<=r<=N and 0<t0<T
        assert d*(Z-1)**2>=(r-d)*T
        count+=local(raw[1:])
        for n in range(l,r+1):
            cover[n].append((t0,T))
        for n in {l,r}:
            for t in (t0,T):
                u=F(1,n)
                x=G*t/t0
                lower=h*C+a*(1-u)+2*u*b+min(2*c,4*c)+c*(2*t-4*u)+f*t
                lower-=x*(9*C-3+3*u)+16*C*k*t+eta*t*t
                # Positive definiteness in sqrt(Delta), without the quotient.
                intercept=lower-(1-3*u)
                coeff=x-(A+1/(4*A) if A else 1)
                linear_sq=(2*t+t*t)/(8*A*A) if A else t
                assert coeff>0 and 4*coeff*intercept>linear_sq
    for n,intervals in cover.items():
        z=F(8)
        for t0,T in sorted(intervals,key=lambda p:-p[1]):
            if T>=z:
                z=min(t0,z)
        assert z<=F(15,1000),n
    print(name,len(rows),"records,",count,"leaves passed",flush=True)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    replay("rows.txt",F(349,1000),246,5)
    replay("rows35.txt",F(7,20),1000,6)
    replay("rows3501.txt",F(3501,10000),1481,6,517)
