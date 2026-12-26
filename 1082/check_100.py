"""Exact proof of the bounded-order inequalities. Run with Python 3.10+ and assertions."""
from fractions import Fraction as F
from math import isqrt

C=F(7,20)
a=F(14,5)
tau=3-a
L=F(11,10)
c=F(4,25)
d=F(1,3)
A0=a-2*c/(L+1)
B0=L/(L+1)
MAJORANTS=[(F(3,2),F(40829,100000)),(F(11,5),F(28482,100000))]
S=10**7

def root(x):
    assert x>=0
    return F(isqrt(x.numerator*S*S//x.denominator)+1,S)

def check(n,k):
    alpha,u=F(k,n),F(1,n)
    eps=3*alpha-1+u
    assert 3+root(3*eps/u)<=a/d
    count,depth=0,0
    for j in range(1,2*k+2):
        m=2*j*u
        Z=3-m
        cap=3*eps-u*Z**2
        if cap<0:
            continue
        Zp=Z-tau
        rest=eps-u*Z
        consts=[H*(2*(s-tau)*rest+(s-tau)**2*(alpha-u))
                for H,s in MAJORANTS]
        const=alpha*c**2/(L+d)+u*(A0*Zp-B0*Zp**2)+tau*(F(1,2)-u)
        stack=[(F(0),cap,F(0),cap,0)]
        while stack:
            w0,w1,D0,D1,depth0=stack.pop()
            count+=1
            depth=max(depth,depth0)
            R=cap-w0-D0
            if R<0:
                continue
            U=u*Z**2+w1
            G=(eps+u*Z+root((alpha-u)*w1))/2
            if G<max(eps,u*Z):
                continue
            Z2=min(Z,root(n*w1))
            b=min((1-5*u)/5,R/m**2)
            if w1<u*(3-4*alpha-2*u)**2:
                b=min(b,u*(2*k+3-j-m)/m)
            b2=(R-b*m**2)/(3-Z2)**2
            J=16*R*root(min(C,b+b2)*U)
            A=3-(2+16*min(C*Z,Z*b+Z2*b2))*R
            Q=2+4*(G-u)
            if A>0:
                V=(J+root(J*J+4*A*R*Q))/(2*A)
                cost=min(base+H*w1 for base,(H,_) in zip(consts,MAJORANTS))
                score=const+cost+D1+V*root((1-2*u)*D1)+(L*R+a/2)*V**2
                if score<F(1,2):
                    continue
            assert depth0<38,(n,k,j,w0,w1,D0,D1)
            if w1-w0>=D1-D0:
                mid=(w0+w1)/2
                stack.extend(((w0,mid,D0,D1,depth0+1),(mid,w1,D0,D1,depth0+1)))
            else:
                mid=(D0+D1)/2
                stack.extend(((w0,w1,D0,mid,depth0+1),(w0,w1,mid,D1,depth0+1)))
    return count,depth

def main():
    if not __debug__:
        raise ValueError("Use assertions.")
    for H,s in MAJORANTS:
        assert (A0-2*H*s)**2<=4*(H+B0)*H*s**2
    records=[]
    for n in range(24,101):
        for k in range((8*n+22)//23,n):
            if k<=C*n:
                count,depth=check(n,k)
                records.append((count,depth))
                print(n,k,count,depth,flush=True)
    print(len(records),"cases,",sum(a for a,b in records),"boxes, maximum depth",max(b for a,b in records))

if __name__=="__main__":
    main()

