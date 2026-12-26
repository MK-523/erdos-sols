"""Verify all interval rows for the integer refinement, using exact rationals."""
from fractions import Fraction as F
from pathlib import Path
from ast import literal_eval
import diamond
import check_shiftfinite as cs
from check_shiftfinite import S

C=F(3504,10000)
LOW,HIGH=137,1333

def verify_one(record,local=True):
    assert len(record)==16 and all(type(x) is int for x in record)
    lo,hi,D,A,*row=record
    assert D>=0
    cs.SHIFT=D
    d=F(D,S)
    A=F(A,S)
    r,T,Z,h,a,b,c,e,f,G,k,eta=(F(x,S) for x in row)
    assert LOW<=lo<=hi<=HIGH and 0<r<T and Z>=1
    assert (Z-1)**2>=hi*T/8
    assert G>1 and 9*G>=h and min(k,eta,A)>=0
    if A:
        assert G>A+1/(4*A)
    corners=[]
    for n in [lo,hi]:
        u=F(1,n)
        for t in [r,T]:
            x=G*t/r
            pen=((2*t+t*t)/(32*A*A*(x-A-1/(4*A))) if A else t/(4*(x-1)))
            diff=(h*C+a*(1-u)+2*b*u+c*((2 if c>=0 else 4)+2*t-4*u)
                  +f*t-x*(9*C-3+3*u)-16*k*C*t-eta*(t*t+2*d*d*(t+2))-1+3*u-pen)
            assert diff>0,(record,t,n,diff)
            corners.append(diff)
    count,depth=cs.proof(row) if local else (0,0)
    if local:
        extra,d2=diamond.extra(row,lo,hi)
        count+=extra
        depth=max(depth,d2)
    return min(corners),count,depth

def check(rows,local=True):
    diamond.diameter_count()
    assert all(n*3504//10000==n*7//20 for n in range(4,LOW))
    assert (F(35064,100000)-C)*(HIGH+1)>F(320,1000)
    stats=[verify_one(r,local) for r in rows]
    print(len(stats),'rows,',sum(q[1] for q in stats),'triangles, depth',max(q[2] for q in stats),
          'minimum margin at least', (min(q[0] for q in stats)*10**10//1)/10**10,flush=True)
    gaps={}
    for n in range(LOW,HIGH+1):
        pos=15*S//1000
        for lo,hi,_,_,t,T,*rest in sorted(rows,key=lambda r:r[4]):
            if lo<=n<=hi and t<=pos:
                pos=max(T,pos)
        if pos<16*S:
            gaps[n]=pos
    assert not gaps, list(gaps.items())[:5]
    print('Coverage and corner checks passed.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions are required. Run without -O.')
    rows=[literal_eval(line) for line in Path(__file__).with_name('rows3504.txt').read_text().splitlines()]
    check(rows)

