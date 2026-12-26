"""Exact finite check for D > 351 n / 1000. Requires check_split.py."""
from fractions import Fraction as F
from check_split import S,proof,read
import check_shiftfinite as cs
import diamond

C=F(351,1000)
BASE=F(219,625)
AFFINE=F(3514,10000)
LIMIT=833

def admissible(n):
    return int(C*n)>int(max(BASE*n,AFFINE*n-F(1,3)))

def lower(n):
    return (3 if n<=77 else 8 if n<=134 else 15)*S//1000

def auxiliary():
    assert (AFFINE-C)*(LIMIT+1)>F(1,3)
    orders=[n for n in range(4,LIMIT+1) if admissible(n)]
    assert len(orders)==84 and min(orders)==57 and max(orders)==755
    for n in orders:
        eps=F(3*int(C*n)+1,n)-1
        assert eps>F(1,23)
        assert (n-2)*(n-4)>8*(n-1)
        i=0 if n<=77 else 1 if n<=134 else 2
        e=F((71,65,60)[i],1000)
        b=F((462,442,425)[i],1000)
        v=F((55,90,123)[i],1000)
        assert eps<=e and 3*e<b*b and F(lower(n),S)<v*v
        assert 3*C*e<(F(35,100)-e)**2 and F(35,100)<3*BASE
        assert F(3,2)-1/(46*C)<F(144,100)
        assert 3*e+3*e/2+F(144,100)**2*C/5+F(3*lower(n),2*S)+b*v<F(1,2)
        x=9*C-3-F(6,755)
        assert (2+48*C)*x<3-F(15,100)
        assert 16*C*x-(2+48*C)*F(6,755)>0
    assert (2+16*C*F(7,4))*F(213,1000)<3-F(15,100)
    assert (16*F(142,1000))**2*C*F(71,1000)<F(36,100)**2
    assert F(15,100)*16>4*F(36,100)+F(213,1000)*F(27,10)
    rounded=F(245,698)
    assert (AFFINE-rounded)*1000>F(1,3)
    assert min(F(1+int(max(C*n,AFFINE*n-F(1,3))),n) for n in range(4,1001))==rounded
    return orders

def margin(rec):
    assert len(rec)==19 and all(type(v) is int for v in rec)
    lo,hi,*row=rec
    low,high,theta,d,A,r,T,Z,h,a,b,c,e,f,G,k,eta=(F(x,S) for x in row)
    assert 57<=lo<=hi<=755 and 0<=low<high<=1 and 0<=theta<1
    assert 0<r<T and Z>=1 and G>1 and 9*G>=h and min(k,eta,A,d)>=0
    if A:
        assert G>A+1/(4*A)
    corners=[]
    for u in (F(1,lo),F(1,hi)):
        for t in (r,T):
            x=G*t/r
            pen=((2*t+t*t)/(32*A*A*(x-A-1/(4*A))) if A else t/(4*(x-1)))
            diff=(h*C+a*(1-u)+2*b*u+c*((2 if c>=0 else 4)+2*t-4*u)
                  +f*t-x*(9*C-3+3*u)-16*k*C*t*high-eta*(t*t+2*d*d*(2+t))-1+3*u-pen)
            corners.append(diff)
    return min(corners)

def local(rec):
    lo,hi,l,b,theta,shift,A,*row=rec
    cnt,dep=proof(row,l,theta,shift,finite=True)
    t,T,Z=row[:3]
    if 6*(Z-S)**2>=min((hi-6)*S,hi*b)*T:
        return cnt,dep
    cs.SHIFT=shift
    count,d=diamond.extra(row,lo,hi)
    return cnt+count,max(dep,d)

def gaps(orders,rows):
    missing=set()
    for n in orders:
        candidates=sorted((v for v in rows if v[0]<=n<=v[1]),key=lambda r:r[7])
        levels=sorted({0,S}|{x for v in candidates for x in v[2:4]})
        for x,y in zip(levels,levels[1:]):
            pos=lower(n)
            for rec in candidates:
                if rec[2]<=x and y<=rec[3] and rec[7]<=pos:
                    pos=max(pos,rec[8])
            if pos<32*S:
                missing.add((n,x,y,pos))
    return sorted(missing)

def check(rows):
    if not __debug__:
        raise SystemExit("Assertions are required.")
    orders=auxiliary()
    diamond.diameter_count()
    margins=[margin(r) for r in rows]
    assert min(margins)>0
    missing=gaps(orders,rows)
    assert not missing,missing[:10]
    print(len(orders),"orders,",len(rows),"records, minimum corner margin times 10^12 rounded down",
          min(margins)*10**12//1,flush=True)
    stats=[local(rec) for rec in rows]
    print(sum(t for t,d in stats),"triangles, maximum depth",max(d for t,d in stats))

if __name__=="__main__":
    check(read("uniform_split.txt"))
