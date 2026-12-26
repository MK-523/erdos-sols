"""Local proof for the positive radial variance refinement.

The candidate weight routine uses approximate arithmetic. All decisions
on whether a subtriangle is proved use integers and exact divisibility.
"""
from math import gcd
from check_shift import S,J,L,PAIRS,add,split,certified

def weights(row,center,l,h,shift):
    """Suggest a convex minorant by minimizing a maximum of four quadratics."""
    t,T,Z,H,a,b,c,e,f,G,k,eta=row
    x,y,r=center
    p,q,z=(x+y-r)/r,(y-x)/r,(4*x-2*r)/r
    psi=max(q*q-1-2*p+shift*z/S,0)
    B=(a+b*z+c*z*z+e*p+f*p*z-eta*psi**2)/G
    A=S*q*q/G
    th=h/S
    U=S*p*p/t
    V=(1-th)/(1-th*l/S)*S*max(0,p)**2/t
    forms=[(1+U,-6,9),(0,-1,3),(0,1,-3),(V,-th,3*th)]
    def active(m):
        idx=max(range(4),key=lambda j:(forms[j][0]*m+forms[j][1])*m+forms[j][2])
        a1,b1,_=forms[idx]
        return idx,2*(a1+A)*m+b1-B
    left=0.
    right=max(12.,(B+6)/(2*(1+U+A))+5.)
    for _ in range(46):
        m=(left+right)*.5
        if active(m)[1]>0:
            right=m
        else:
            left=m
    i,f1=active(left)
    j,f2=active(right)
    w=[0]*4
    if f1<0<f2 and i!=j:
        w[i]=round(S*f2/(f2-f1))
        w[j]=S-w[i]
    else:
        w[j]=S
    return tuple(w)

def coeff(tri,row,high,j,w,l,h,shift):
    """Compute the six polarized entries of A, B, D after mixing.

    Denominators for l,h,shift and the four mixing weights are S.
    Let Q=S*(S*S-l*h). The common scale is 2*S*J^2*Q,
    with a further factor t0_int on A as required by certified().
    """
    t,T,Z,H,a,b,c,e,f,G,k,eta=row
    assert len(w)==4 and all(type(i) is int and i>=0 for i in w) and sum(w)==S
    assert type(j) is int and j>=0
    base=S*S-l*h
    Q=S*base
    scale=L*Q
    mix=G*w[0]*L*base
    # Coefficient multiplying m-3, including -theta from the last branch.
    assert base%S==0
    lin=G*L*(base*(w[2]-w[1])-w[3]*h*(base//S))
    bonus=G*w[3]*L*S*(S-h)
    b0=2*(a*scale+6*mix-lin)
    d0=2*(9*mix-3*lin-H*scale)
    d1=32*k*scale if high else 0
    slope,offset=4*eta*j*J*Q,2*eta*j*j*Q
    assert (slope*shift)%(2*S)==0
    b1,b2,b3,b4=b*scale,2*c*scale,e*scale,f*scale
    vs=[(x+y-r,y-x,4*x-2*r,r,x-r) for x,y,r in tri]
    if min(pt[0] for pt in vs)<0:
        bonus=0
    out=[]
    for i,k0 in PAIRS:
        p,q,z,r,v=vs[i]
        P,Q1,Z,R,V=vs[k0]
        rr=r*R
        D=d0*rr+d1*v*V
        if D<0:
            return None
        qq,pr=q*Q1,p*R+P*r
        B=(b0+offset)*rr+b1*(z*R+Z*r)+b2*z*Z+b3*pr+b4*(p*Z+P*z)
        B-=slope*(qq-rr-pr)+(slope*shift//(2*S))*(z*R+Z*r)
        A=2*(S*scale*t*qq+mix*t*rr+(mix+bonus)*S*p*P)
        out.append((A,max(0,B),D))
    return out

def accepted(tri,row,high,l,h,shift):
    center=add(add(*tri[:2]),tri[2])
    x,y,r=center
    psi=((y-x)**2-r*r-2*(x+y-r)*r)*S+shift*(4*x-2*r)*r
    j=min(100000*J,max(0,(J*psi+S*r*r//2)//(S*r*r)))
    def ok(w,a):
        return certified(coeff(tri,row,high,a,w,l,h,shift),row[0])
    initial=(S,0,0,0)
    if ok(initial,j):
        return True
    guess=weights(row,center,l,h,shift)
    if guess!=initial and ok(guess,j):
        return True
    return bool(j and (ok(initial,0) or ok(guess,0)))

def proof(row,l,h,shift,finite=False):
    if not __debug__:
        raise RuntimeError("Use assertions.")
    assert len(row)==12 and all(type(v) is int for v in [*row,l,h,shift])
    assert 0<=l<=S and 0<=h<S and shift>=0
    t,T,Z,H,a,b,c,e,f,G,k,eta=row
    assert 0<t<=T and Z>=S and G>0 and k>=0 and eta>=0
    count=level=lo=0
    while lo<=Z:
        hi=min(Z,max(S,2*lo))
        g=gcd(gcd(lo,hi),S)
        tri=((lo//g,0,S//g),(hi//g,0,S//g),(0,hi//g,0))
        if lo==Z:
            if finite:break
            tri=((lo//g,0,S//g),(lo//g,0,0),(0,lo//g,0))
        stack=[(tri,0)]
        while stack:
            tri,depth=stack.pop()
            count+=1
            level=max(level,depth)
            if accepted(tri,row,lo>=S,l,h,shift):
                continue
            if depth>=26:
                raise ArithmeticError("not certified",row,tri)
            stack.extend((p,depth+1) for p in split(tri))
        if lo==Z:break
        lo=hi
    return count,level
