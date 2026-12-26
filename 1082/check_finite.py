"""Exact checks for the finite-order extension of the tail argument, Python 3.10+."""
from fractions import Fraction as F
from math import isqrt

S = 10**8
C = F(8,23)

def root(x):
    assert x>=0
    return F(isqrt(x.numerator*S*S//x.denominator)+1,S)

def check(n,k):
    alpha,u=F(k,n),F(1,n)
    eps=3*alpha-1+u
    count,depth=0,0
    for edges in range(1,2*k+2):
        Z=3-2*edges*u
        cap=3*eps-u*Z**2
        if cap<0:
            continue
        B0=u*Z**2
        stack=[(0,cap,0,cap,0)]
        while stack:
            w0,w1,D0,D1,h=stack.pop()
            count+=1
            depth=max(depth,h)
            R=cap-w0-D0
            if R<0:
                continue
            U=B0+w1
            G=(eps+u*Z+root((alpha-u)*w1))/2
            if G<max(eps,u*Z):
                continue
            assert G-u*Z<=F(3,2)*(alpha-u)
            B=3*G-B0-(G-u*Z)**2/(alpha-u)
            beta=min(C,R/(3-Z)**2)
            A=3-(2+16*Z*beta)*R
            J=16*R*root(beta*U)
            Q=2+4*(G-u)
            if A>0:
                V=(J+root(J*J+4*A*R*Q))/(2*A)
                b=min(U,V*root(R*max(0,U-eps**2/alpha)))
                score=D1+B+V*root((1-2*u)*D1)+2*b-b*b/U+F(3,2)*V**2
                if score<F(1,2):
                    continue
            assert h<32,(n,k,Z,w0,w1,D0,D1)
            if w1-w0>=D1-D0:
                mid=(w0+w1)/2
                stack.extend(((w0,mid,D0,D1,h+1),(mid,w1,D0,D1,h+1)))
            else:
                mid=(D0+D1)/2
                stack.extend(((w0,w1,D0,mid,h+1),(w0,w1,mid,D1,h+1)))
    return count,depth

def main():
    if not __debug__:
        raise ValueError("Use assertions.")
    assert (F(35032,100000)-C)*131>F(326,1000)
    records=[]
    for n in range(4,131):
        for k in range(n//3+1,n):
            if k<C*n and 100000*k>35032*n-32600:
                count,depth=check(n,k)
                records.append((count,depth))
                print(n,k,count,depth,flush=True)
    print(len(records),"finite cases,",sum(a for a,b in records),"boxes, maximum depth",max(b for a,b in records))

if __name__=="__main__":
    main()

