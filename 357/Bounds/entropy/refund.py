"""Local refunds and exact paired-bin certificate, as in Refund.md."""
from itertools import product
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json
if not __debug__:raise RuntimeError('Enable assertions')
def series(x,m=28):
    return sum(x**i/factorial(i) for i in range(m+1))
r=Q(23105,100000)
mu=Q(85685,1000000)
eps=Q(565,10000)
assert series(3*r)>2 and series(2*r)>Q(4,3)
assert series(5*r-eps)>3 and series(2*r-eps)>Q(4,3)
assert series(Q(6931,10000),20)+Q(2,factorial(21))<2
table=json.loads(Path(__file__).with_name('nodes.json').read_text())
nodes=[(Q(0),r)]+[(Q(m,10**6),Q(a,10**6)) for m,a,*_ in table]
assert nodes[1]==(mu,r-mu)

def integral(lam):
    assert nodes[-1][1]<=lam<r
    rate=lam
    for (u,a),(v,b) in zip(nodes,nodes[1:]):
        assert a>b>0 and v>u
        if a<=lam:break
        t=max(lam,b)
        z=(a-t)/(a+t)
        assert 0<=z<1
        low=2*sum(z**j/j for j in range(1,40,2))
        h=(v-u)/(a-b)
        rate+=(u+a*h)*(lam/t-lam/a)-lam*h*low
    return rate

# As in Growth.md. Pattern orders are listed last query first.
orders=[(0,0,0),(1,1,1)]+[(0,)*a+(1,)*b for a in range(3) for b in range(3) if a+b]
def safe(P,c,log2):
    for i in [0,1]:
        if c*(10,4)[i]>eps*P[i] or c*(2,2)[i]>r*P[i]: return False
    for order in orders:
        f=None
        for i in order:
            p=P[i]
            if f is None:
                f=log2*p
            else:
                t=min(f,2*p)
                f=t/2-t*t/(8*p)
            f-=(12,6)[i]*c
            if f<0:return False
    return True

def discount(lam):
    # Each fine interval inside (a,b] pairs with its dilate by 5/4.
    total=Q(0)
    scale=lam/Q(1107,10000)
    assert 0<scale<=Q(4,3)
    for j in range(4800,6000):
        a,b=scale*j/10000,scale*(j+1)/10000
        P=((lam/b-r+mu)/mu,(4*lam/(5*b)-r+mu)/mu)
        assert 0<P[1]<=P[0]<1
        cap=min((r-lam/a)/5,(r-4*lam/(5*a))/2)
        assert cap>0
        # Floating point is used only for choosing a candidate.
        approx=tuple(map(float,P))
        lower,upper=0,int(cap*10**9)+1
        while lower+1<upper:
            mid=(lower+upper)//2
            if safe(approx,mid/10**9,.6931):lower=mid
            else:upper=mid
        c=Q(max(0,lower-1),10**9)
        assert 0<=c<=cap and safe(P,c,Q(6931,10000))
        total+=c*(b-a)/4
    return total

def upper(x):return -(-x*10**12//1)
def check_local():
    # Starts in [r-4,r] cannot be adjacent. A last center at r-4
    # cannot also be a start. These necessary tests suffice.
    types=set()
    for bits in product((0,1),repeat=5):
        if any(x and y for x,y in zip(bits,bits[1:])):continue
        for end in (0,1):
            if bits[0] and end:continue
            w=2*sum(bits[:4])+bits[4]+end
            assert w<=5
            if w==5:types.add((bits,end))
    assert types=={((1,0,1,0,1),0),((0,1,0,1,0),1)}
    # A crowded gap with first center t gets refunds from t+2, t+3.
    # Test all singleton masks on [t,t+5]. In a deficient gap the
    # integer X is at least 3 and below 3+q, with q=1 or 2.
    cases=0
    for marks in product((0,1),repeat=6):
        cost=marks[0]+marks[5]+2*sum(marks[1:5])
        for left,right in product((0,1),repeat=2):
            if left>marks[2] or right>marks[3]:continue
            q=left+right
            for X in range(max(3,cost),3+q):
                assert X-3==q-1
                # Reflect the offsets for a request to the right.
                for use,z in ((left,marks),(right,marks[::-1])):
                    if not use:continue
                    cases+=1
                    spacing=12-2*sum(z[:4])
                    # The singleton at t, if present, lowers the
                    # minimum margin by one. Other flags only help.
                    joint=spacing-(6-z[0])
                    partner=joint-(X-3)
                    # If the partner has exactly two centers its
                    # possible refunds are at offsets 0 and 1.
                    partner_q=z[0]+z[1]
                    assert partner>=1 and partner_q<=1
                    if partner_q:assert partner>=3
    print("Weight-five types",len(types),"deficient request cases",cases)

if __name__=='__main__':
    check_local()
    lam=Q(108504,10**6)
    loss=discount(lam)
    s=integral(lam)
    print('Slope price',lam)
    print('Log bound before discount, upper units 10^-12',upper(s))
    print('Paired-bin discount',loss)
    x=s-loss
    assert 0<x<1
    b=series(x,20)+2*x**21/factorial(21)
    print('Log bound, upper units 10^-12',upper(x))
    print('Base bound, upper units 10^-12',upper(b))
    assert b<Q(1164331582514,10**12)<Q(1164332,10**6) and x<Q(152147173445,10**12)
    print('Verified growth base below 1.164332')
