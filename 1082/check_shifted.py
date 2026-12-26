"""Unbounded distance certificate. Run with assertions, Python 3.10+."""
from fractions import Fraction as F
from pathlib import Path
from ast import literal_eval
import check_shift
from check_shift import S

C=F(35064,100000)
J=F(8,25)
N=500

def margin(rec,C=C,J=J,N=N):
    assert len(rec)==14 and all(type(x) is int for x in rec)
    d,A,r,T,Z,h,a,b,c,e,f,G,k,eta=(F(x,S) for x in rec)
    assert d>=0
    assert 0<r<T and Z>=1 and G>1 and 9*G>=h and min(k,eta,A)>=0
    if A:
        assert G>A+1/(4*A)
    corners=[]
    for u in (F(0),F(1,N)):
        alpha=C-J*u
        for t in (r,T):
            x=G*t/r
            pen=((2*t+t*t)/(32*A*A*(x-A-1/(4*A))) if A else t/(4*(x-1)))
            diff=(h*alpha+a*(1-u)+2*b*u+c*((2 if c>=0 else 4)+2*t-4*u)
                  +f*t-x*(9*alpha-3+3*u)-16*k*C*t-eta*(t*t+2*d*d*(2+t))-1+3*u-pen)
            corners.append(diff)
    return min(corners)

def check(rows):
    assert (C-F(7,20))*N<=J
    assert (9*C-3+(3-9*J)/N)*C<F(4,17)**2
    pos=15*S//1000
    cnt=dep=0
    for row in sorted(rows,key=lambda r:r[2]):
        assert row[2]<=pos,(pos,row)
        pos=max(pos,row[3])
        assert margin(row)>0, (row,margin(row))
        check_shift.SHIFT=row[0]
        c,d=check_shift.proof(row[2:])
        cnt+=c
        dep=max(dep,d)
    assert pos>=64*S,pos
    print(len(rows),"rows,",cnt,"triangles, maximum depth",dep)
    print("Minimum corner margin exceeds",(min(map(margin,rows))*10**10//1)/10**10)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions are required. Run without -O.")
    check([literal_eval(s) for s in Path(__file__).with_name("shifted.txt").read_text().splitlines()])
