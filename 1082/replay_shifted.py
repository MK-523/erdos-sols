"""Second numerical replay of the integral-degree certificates.

This companion script checks the shifted and diameter results.
Only mixture(), a heuristic for selecting a rational weight, is shared
with the first local verifier. Every proposed minorant is checked here.
Requires Python 3.10 or later. Run without -O.
"""
from math import isqrt
import ast
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations_with_replacement
import check_shiftfinite as cs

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

limit=None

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
    assert (2*j*J*cs.SHIFT)%S==0
    A=q**2*S*K*t+W*(r*r*t+S*p*p)
    B=t*(K*(a*r*r+b*lam*r+c*lam**2+e*p*r+f*p*lam)
        +(6*W-V)*r*r-eta*(2*j*J*(q*q-r*r-2*p*r)+(2*j*J*cs.SHIFT//S)*lam*r-j*j*r*r))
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
    if limit and all(2*limit*d>=30*b and limit**2*d+900*a>=30*limit*b
                     for a,b,d in zip(A,R,D)):
        return True
    for entries in products.values():
        if sum(4*A[i]*D[k]-R[i]*R[k] for i,k in entries)<0:
            return False
    return True

def leaf(row,high,V):
    center=add(V[0],add(V[1],V[2]))
    x,y,r=center
    assert r>0
    j=(J*((y-x)**2-r*r-2*(x+y-r)*r)+r*r//2)//(r*r)
    j=min(10000*J,max(0,j+J*cs.SHIFT*(4*x-2*r)//(S*r)))
    if quartic(row,high,j,S,0,V):
        return True
    w,s=cs.mixture(row,center)
    if w<S and quartic(row,high,j,w,s,V):
        return True
    return j>0 and (quartic(row,high,0,S,0,V) or quartic(row,high,0,w,s,V))

def local(row,n=None,upper=None):
    global limit
    t,T,Z,h,a,b,c,e,f,G,k,eta=row
    assert Z>=S and k>=0 and eta>=0 and G>S and 9*G>=h
    ends=[0,S]
    while ends[-1]<Z:
        ends.append(min(Z,3*ends[-1]))
    tot=0
    pieces=[(L,R,None) for L,R in zip(ends,ends[1:])]
    if n is None:
        pieces.append((Z,None,None))
    elif 6*(Z-S)**2<(upper-6)*T*S:
        assert Z>=5*S and 8*(Z-S)**2>=upper*T*S
        end=S+isqrt((upper-6)*T*S//6)+1
        assert 6*(end-S)**2>=(upper-6)*T*S
        pieces.append((Z,end,n))
    for L,R,limit in pieces:
        if R is None:
            start=((L,0,S),(S,0,0),(0,S,0))
        else:
            start=((L,0,S),(R,0,S),(0,R,0))
        stack=[(start,0)]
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

def replay(name,C,low,top,end,loss=F(0)):
    rows=Path(__file__).with_name(name).read_text().splitlines()
    count=0
    cover={n:[] for n in range(low,top+1)}
    for line in rows:
        data=ast.literal_eval(line)
        assert all(type(i) is int for i in data)
        if loss:
            l=r=0
            shift,*raw=data
            us=[F(0),F(1,500)]
        else:
            l,r,shift,*raw=data
            assert low<=l<=r<=top
            us=[F(1,l),F(1,r)]
        A,t0,T,Z,h,a,b,c,e,f,G,k,eta=(F(v,S) for v in raw)
        assert A>=0 and 0<t0<T and shift>=0
        cs.SHIFT=shift
        ds=F(shift,S)
        count+=local(raw[1:],None if loss else l,r)
        for n in range(l,r+1):
            cover[n].append((t0,T))
        for u in us:
            for t in [t0,T]:
                x=G*t/t0
                lower=(h-9*x)*(C-loss*u)+(1-u)*(a+3*x)+2*u*b+min(2*c,4*c)+c*(2*t-4*u)+f*t
                lower-=16*C*k*t+eta*(t*t+2*ds*ds*(t+2))
                intercept=lower-(1-3*u)
                coeff=x-(A+1/(4*A) if A else 1)
                linear_sq=(2*t+t*t)/(8*A*A) if A else t
                assert coeff>0 and 4*coeff*intercept>linear_sq
    for n,intervals in cover.items():
        z=F(end)
        for t0,T in sorted(intervals,key=lambda p:-p[1]):
            if T>=z:
                z=min(t0,z)
        assert z<=F(15,1000),n
    print(name,len(rows),"records,",count,"leaves passed",flush=True)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    replay("shifted.txt",F(35064,100000),0,0,64,F(8,25))
    replay("rows3503.txt",F(3503,10000),177,941,8)
    replay("rows3504.txt",F(219,625),137,1333,16)
