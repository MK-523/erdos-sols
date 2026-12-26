"""Local integer certificate for an interval of the distance inequality.

proof(row) accepts (t0,T,Z,h,a,b,c,e,f,G,kappa,eta) scaled by 10**8,
G = gamma*t0. Returns (triangles inspected, maximum refinement depth).
It proves the local inequality on 0 <= z < infinity (Z is the last finite split), ell >= 0 and m >= 0.
It does not check margins or coverage of the parameter intervals.
"""
from math import gcd, isqrt

SHIFT = 0
S = 100_000_000
J = 1_000_000       # denominator of the tangent to the squared positive part
L = J*J            # common multiple of S and J**2
PAIRS = ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))
MAX_DEPTH = 26

def add(p,q):
    return p[0]+q[0],p[1]+q[1],p[2]+q[2]

def split(tri):
    x,y,z = tri
    a,b,c = add(y,z),add(z,x),add(x,y)
    return ((a,b,c),(add(x,x),b,c),(add(y,y),c,a),(add(z,z),a,b))

def mixture(row,w):
    """Pick a rational minorant of the maximum at the center ray.

    The three branches, divided by G, are U*m**2-6*m+9 and
    s*(m-3) for s = -1,+1, with U=1+p**2/t0. At most one
    linear branch can beat the quadratic at its minimizer.
    If it does, mix at the nearest relevant crossing so that the
    derivative vanishes, or choose the linear branch alone.
    These are just proposals. Their validity is checked separately.
    """
    t,T,Z,h,a,b,c,e,f,G,k,eta = row
    x,y,r = w
    p,q,lam = x+y-r,y-x,4*x-2*r
    rr = r*r
    psi = max(0,q*q-rr-2*p*r+SHIFT*(4*x-2*r)*r//S)
    d = t*rr
    u = d+S*p*p           # U = u/d
    B = (a*rr + b*lam*r + c*lam*lam + e*p*r + f*p*lam)*rr - eta*psi*psi
    A,H = S*q*q*rr,G*rr*rr
    # Minimizer of the cost with only the quadratic branch = num/den.
    num = (B+6*H)*d
    den = 2*(A*d+H*u)
    if num<=0 or 24*u>=25*d:
        return S,0
    s = -1 if num<3*den else 1
    j = 6+s
    if u*num*num - d*den*(j*num-(9+3*s)*den) >= 0:
        return S,0
    # Positive discriminant is guaranteed by the preceding strict inequality.
    delta = d*(j*j*d-4*(9+3*s)*u)
    scale = 10**16
    root = isqrt(delta*scale*scale)
    diff = abs((B-s*H)*u-A*j*d)
    top = S*d*(diff*scale-A*root)
    bottom = H*u*root
    v = max(0,min(S,(top+bottom//2)//bottom))
    return v,s

def coefficients(tri,row,high,j,v,s):
    """Symmetric polarizations of A, B_upper and D in A*m²-B*m+D.

    v/S of the quadratic penalty plus 1-v/S of s*(m-3) is below
    the maximum. j/J is a tangent for the squared positive part.
    A is scaled by 2*S*L*t and B,D by 2*S*L, where t is the
    integer t0 numerator. D must be checked again after mixing.
    """
    t,T,Z,h,a,b,c,e,f,G,k,eta = row
    if not (0<=v<=S and s in (-1,0,1) and j>=0):
        raise ValueError("invalid minorant")
    mix = G*v*(L//S)
    lin = G*s*(S-v)*(L//S)
    b0 = 2*(a*L + 6*mix-lin)
    d0 = 2*(9*mix-3*lin-h*L)
    d1 = 32*k*L if high else 0
    slope,offset = 4*eta*j*J,2*eta*j*j
    assert (slope*SHIFT)%(2*S)==0
    a0,a1 = 2*S*L*t,2*mix
    b1,b2,b3,b4 = b*L,2*c*L,e*L,f*L
    vs = [(x+y-r,y-x,4*x-2*r,r,x-r) for x,y,r in tri]
    out = []
    for i,l in PAIRS:
        p,q,z,r,w = vs[i]
        P,Q,Z,R,W = vs[l]
        rr = r*R
        D = d0*rr+d1*w*W
        if D<0:
            return None
        qq,pr = q*Q,p*R+P*r
        B = (b0+offset)*rr+b1*(z*R+Z*r)+b2*z*Z+b3*pr+b4*(p*Z+P*z)
        B -= slope*(qq-rr-pr) + (slope*SHIFT//(2*S))*(z*R+Z*r)
        A = a0*qq+a1*(t*rr+S*p*P)
        out.append((A,max(0,B),D))
    return out

def certified(values,t):
    """Every coefficient of 4*A*D-t*B_upper**2 must be nonnegative."""
    if values is None:
        return False
    if all(B==0 for _,B,_ in values):
        return True  # A >= 0 by construction, D >= 0 already checked
    def cross(i,j):
        a,b,d = values[i]
        A,B,D = values[j]
        return 2*(a*D+A*d)-t*b*B
    # PAIRS index the six symmetric vertex pairs 00,01,02,11,12,22.
    # Group the 15 degree-four monomials by vertex multiplicities.
    return (cross(0,0)>=0 and cross(3,3)>=0 and cross(5,5)>=0
        and cross(0,1)>=0 and cross(0,2)>=0 and cross(3,1)>=0
        and cross(3,4)>=0 and cross(5,2)>=0 and cross(5,4)>=0
        and cross(0,3)+2*cross(1,1)>=0
        and cross(0,5)+2*cross(2,2)>=0
        and cross(3,5)+2*cross(4,4)>=0
        and cross(0,4)+2*cross(1,2)>=0
        and cross(3,2)+2*cross(1,4)>=0
        and cross(5,1)+2*cross(2,4)>=0)

def accepted(tri,row,high):
    center = add(add(*tri[:2]),tri[2])
    x,y,r = center
    j = max(0,(J*((y-x)**2-r*r-2*(x+y-r)*r+SHIFT*(4*x-2*r)*r//S)+r*r//2)//(r*r))
    j = min(j,J*100000)
    t = row[0]
    if certified(coefficients(tri,row,high,j,S,0),t):
        return True
    v,s = mixture(row,center)
    if v!=S and certified(coefficients(tri,row,high,j,v,s),t):
        return True
    if j:
        if certified(coefficients(tri,row,high,0,S,0),t):
            return True
        if v!=S and certified(coefficients(tri,row,high,0,v,s),t):
            return True
    return False

def proof(row):
    """Verify the local envelope exactly. Raise ArithmeticError on failure."""
    if len(row)!=12 or not all(type(v) is int for v in row):
        raise ValueError("expected 12 built-in integers scaled by 10**8")
    t,T,Z,h,a,b,c,e,f,G,k,eta = row
    if not (0<t<=T and Z>=S and G>0 and k>=0 and eta>=0):
        raise ValueError("inconsistent interval or signs")
    # Each strip is the cone spanned by its two finite endpoints
    # (z,0,1) and the vertical ray (0,1,0). Subdivide its triangle.
    count = level = lo = 0
    while lo<=Z:
        hi = min(Z,max(S,2*lo))
        g = gcd(gcd(lo,hi),S)
        tri = ((lo//g,0,S//g),(hi//g,0,S//g),(0,hi//g,0))
        if lo==Z:
            tri = ((lo//g,0,S//g),(lo//g,0,0),(0,lo//g,0))
        stack = [(tri,0)]
        while stack:
            tri,depth = stack.pop()
            count += 1
            if depth>level:
                level = depth
            if accepted(tri,row,lo>=S):
                continue
            if depth>=MAX_DEPTH:
                x,y,r = add(add(*tri[:2]),tri[2])
                raise ArithmeticError("uncertified near (z,ell)=(%d/%d,%d/%d)"
                                      % (x,r,y,r),row,tri)
            stack.extend((p,depth+1) for p in split(tri))
        if lo==Z: break
        lo = hi
    return count,level

