"""Read the verified one-step parameters and combine with the prior checks."""
from pathlib import Path
from fractions import Fraction as Q
import sys
if not __debug__:raise RuntimeError("Run with assertions enabled")
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"entropy"))
import refund
def upper(x):
    return -(-x*10**12//1)
output=Path(sys.argv[1]).read_text()
new=[]
for line in output.splitlines():
    if line.startswith("verified "):
        _,m,a,*_=line.split()
        new.append((Q(int(m),10**6),Q(int(a),10**6)))
assert len(new)>=3
h=[]
for x,y in sorted(refund.nodes+new):
    if h and y>=h[-1][1]:continue
    while len(h)>=2:
        u,a=h[-2];v,b=h[-1]
        if (a-b)*(x-v)>(b-y)*(v-u):break
        h.pop()
    h.append((x,y))
assert h[:2]==refund.nodes[:2]
print("Active pairs, in millionths",[(int(x*10**6),int(y*10**6))for x,y in h])
refund.nodes=h
refund.check_local()
lam=Q(104790,10**6)
s=refund.integral(lam)
loss=refund.discount(lam)
print("Slope price",lam)
print("Undiscounted logarithm, upper units of 10^-12",upper(s))
print("Discount",loss)
x=s-loss
assert 0<x<1
u=refund.series(x,20)+2*x**21/refund.factorial(21)
print("Discounted logarithm, upper units of 10^-12",upper(x))
print("Exponential, upper units of 10^-12",upper(u))
assert x<Q(151745284589,10**12)
assert u<Q(1163863744641,10**12)<Q(1163864,10**6)
print("Verified growth base below 1.163864")
