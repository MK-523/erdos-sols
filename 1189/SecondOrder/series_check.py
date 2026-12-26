"""Numerical check for the constant definitions, independent of Lean.
The tail bounds are analytic. Printed floating-point endpoints are approximate.
"""
from math import fsum, log, log1p, sqrt

def bounds(m):
    terms = [log1p(1/j) for j in range(1, m+1)]
    tau = fsum(u*u for u in terms)
    b = fsum(-u*u*log(u) for u in terms)
    # 1/(j+1) <= g_{j-1} <= 1/j. The two tail integrals start at m+2 and m.
    lo, hi = tau+1/(m+2), tau+1/m
    blo, bhi = b+(1+log(m+2))/(m+2), b+(1+log(m))/m
    return [(lo,hi),(-bhi,-blo),(4*sqrt(lo)/3,4*sqrt(hi)/3),
            (log(lo)/2+11/6+blo/hi,log(hi)/2+11/6+bhi/lo)]
if __name__ == '__main__':
    prev = None
    for n in (10000,100000,1000000):
        ans=bounds(n)
        if prev is not None:
            assert all(a<=c<=d<=b for ((a,b),(c,d)) in zip(prev,ans))
        prev = ans
    for label,(l,h) in zip(('tau','beta','leading','correction'),ans):
        print(label,format(l,'.13f'),format(h,'.13f'))
