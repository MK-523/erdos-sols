"""Extra check above the matching threshold for a rare diameter."""
from math import isqrt
import check_shiftfinite as local
from check_shiftfinite import S,J,coefficients,split,add,certified

def accept(tri,row,n,M):
    x,y,r=add(add(*tri[:2]),tri[2])
    j=max(0,(J*((y-x)**2-r*r-2*(x+y-r)*r+local.SHIFT*(4*x-2*r)*r//S)+r*r//2)//(r*r))
    for j0 in (j,0,j//2,2*j//3):
        vals=coefficients(tri,row,True,j0,S,0)
        if vals is None:
            continue
        if certified(vals,row[0]):
            return True
        # D - delta B + delta^2 A with delta=M/n. A is scaled by t0_int.
        # Together with 2D - delta B >= 0, these guarantee positivity
        # for 0<=m<=delta by the degree-two Bernstein basis in m/delta.
        if all(2*n*D>=M*B and n*(n*D-M*B)*row[0]+M*M*A>=0 for A,B,D in vals):
            return True
    return False

def extra(row,l,r,M=30):
    t,T,Z,*rest=row
    Z2=S+isqrt((r-6)*T*S//6)+1
    if 6*(Z-S)**2>=(r-6)*T*S:
        return 0,0
    assert Z>=5*S
    assert 8*(Z-S)**2>=r*T*S and 6*(Z2-S)**2>=(r-6)*T*S
    tri=((Z,0,S),(Z2,0,S),(0,Z2,0))
    stack=[(tri,0)]
    count=depth=0
    while stack:
        v,d=stack.pop()
        count+=1
        depth=max(depth,d)
        if accept(v,row,l,M):
            continue
        if d>=23:
            raise ArithmeticError(l,r,t,T,Z,v)
        stack.extend((w,d+1) for w in split(v))
    return count,depth


def diameter_count():
    """Check the two continuous cases using a rational 100 by 25 grid."""
    from fractions import Fraction as F
    scale=10**7
    def lower_y(x,w):
        rad=(1+w)*(x+w)
        root=F(1+isqrt(rad.numerator*scale**2//rad.denominator),scale)
        return 4+x+4*w-4*root
    assert lower_y(F(3,2),F(1,4))>F(1,2)
    for i in range(100,200):
        left,right=F(i,100),F(i+1,100)
        for j in range(25):
            a,b=F(j,100),F(j+1,100)
            y=lower_y(right,b)
            assert y>0
            assert 6+2*(left-1)**2+10*y*y>8
            assert left**2+(F(138,25)+F(13,25)*a-right)**2/4+11*y*y>8
    print("Diameter check passed on 2500 rectangles.")
