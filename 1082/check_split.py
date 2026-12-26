"""Unbounded-distance certificate with a separate positive-radius variance."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from ast import literal_eval
from check_positive import S,proof

def margin(rec,C,J,N):
    assert len(rec)==17 and all(type(x) is int for x in rec)
    low,high,theta,d,A,r,T,Z,h,a,b,c,e,f,G,k,eta=(F(x,S) for x in rec)
    assert 0<=low<high<=1 and 0<=theta<1
    assert d>=0 and 0<r<T and Z>=1 and G>1 and 9*G>=h and min(k,eta,A)>=0
    if A:
        assert G>A+1/(4*A)
    corners=[]
    for u in (F(0),F(1,N)):
        alpha=C-J*u
        for t in (r,T):
            x=G*t/r
            pen=((2*t+t*t)/(32*A*A*(x-A-1/(4*A))) if A else t/(4*(x-1)))
            diff=(h*alpha+a*(1-u)+2*b*u+c*((2 if c>=0 else 4)+2*t-4*u)
                  +f*t-x*(9*alpha-3+3*u)-16*k*C*t*high-eta*(t*t+2*d*d*(2+t))-1+3*u-pen)
            corners.append(diff)
    return min(corners)

def coverage(rows,limit):
    levels=sorted({0,S}|{v for r in rows for v in r[:2]})
    for x,y in zip(levels,levels[1:]):
        pos=15*S//1000
        for row in sorted(rows,key=lambda r:r[5]):
            if row[0]<=x and y<=row[1] and row[5]<=pos:
                pos=max(pos,row[6])
        assert pos>=limit*S,(x,y,pos)

def check(rows,C,J,N,limit):
    if not __debug__:
        raise SystemExit("Assertions are required. Run without -O.")
    assert J==F(1,3) and N>=20 and (C-F(219,625))*N<=J
    assert C<=F(352,1000) and (9*C-3)*C<F(limit,1)/(4*(1+4*limit+4*isqrt(limit)))
    assert isqrt(limit)**2==limit
    coverage(rows,limit)
    cnt=dep=0
    for rec in rows:
        assert margin(rec,C,J,N)>0, (rec,margin(rec,C,J,N))
        c,d=proof(rec[5:],rec[0],rec[2],rec[3])
        cnt+=c
        dep=max(dep,d)
    print(len(rows),"rows,",cnt,"triangles, maximum depth",dep)
    print("Minimum corner margin times 10^12, rounded down:",min(margin(r,C,J,N) for r in rows)*10**12//1)

def read(name):
    return [literal_eval(s) for s in Path(__file__).with_name(name).read_text().splitlines()]

if __name__=="__main__":
    check(read("positive.txt"),F(351,1000),F(1,3),500,100)
    check(read("positive4.txt"),F(3514,10000),F(1,3),333,144)
