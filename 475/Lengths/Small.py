"""Reference small-step construction. Large-case and repair tests are in Audit.py."""
from itertools import accumulate
from random import Random
from collections import Counter
rng=Random(475129)
counts=Counter()

def constants(t):
    K=8*t+8
    H=16*t*(K+3)+4*K+20
    D=128*t*H**2
    h=4096*D**2
    return K,H,D,h,(H+1)*(h*h+H)+H

def verify(w,U,m,s,L):
    assert sorted(w)==sorted(U)
    v=list(accumulate(w,initial=0))
    assert -m<=min(v) and max(v)<=m+s and v[-1]==s
    for d in L:
        assert all(x!=y for x,y in zip(v,v[d:]))

def rank_order(A,mark):
    # Repeated independent trials implement Rank.md. Its proof supplies
    # positive success probability on every trial.
    def side(W,z,d):
        wait=[]
        out=[]
        for x in W:
            wait.insert(0,x)
            while wait and z+d*wait[0] not in mark[len(out)+1 if d>0 else len(A)-1-len(out)]:
                y=wait.pop(0)
                z+=d*y
                out.append(y)
        return None if wait else out
    while True:
        rng.shuffle(A)
        k=len(A)//2
        l=side(A[:k],0,1)
        r=side(A[k:][::-1],sum(A),-1)
        if l is not None and r is not None:return l+r[::-1]

def small(U,m,L,back):
    s=sum(U)
    t=len(L)
    K,H,*_=constants(t)
    R=sorted((-x if back else x) for x in U if (x<0)==back)[:H]
    assert len(R)==H and R[-1]*H<=m and len(U)>=H+K+2
    e=0 if back else s
    W=[-x if back else x for x in U]
    A=list(set(W)-set(R))
    n=len(U)
    low,high=-m,m+s
    past=[s-e]
    word=[]
    future={n:e}
    room=m//H
    def ok(r,z):
        return all((r<d or r-d>=len(past) or past[r-d]!=z)
                   and future.get(r+d)!=z for d in L)
    def put(x):
        z=past[-1]+x
        assert low<=z<=high and ok(len(past),z)
        word.append(x)
        past.append(z)
    def capacity(z,A):return [x for x in A if low<=z+x<=high]
    while len(A)>K:
        z=past[-1]
        fit=capacity(z,A)
        assert len(fit)*2>=len(A)
        pos=sum(x>0 for x in A)
        direction=2*pos<len(A) if 2*pos!=len(A) else fit[0]>0
        b=max((x for x in A if (x>0)==direction),key=abs,default=None)
        for x in fit:
            if not ok(len(past),z+x):continue
            if len(capacity(z+x,[u for u in A if u!=x]))*2<len(A)-1:
                assert b and b!=x and low<=z+x+b<=high
                if not ok(len(past)+1,z+x+b):continue
                put(x); put(b)
                A.remove(b)
            else:put(x)
            A.remove(x)
            break
        else:raise AssertionError('greedy step')
    if past[-1]>high-room:
        b=min(A)
        z=past[-1]
        assert -b>room
        for x in capacity(z,A):
            if x==b or not ok(len(past),z+x):continue
            if z+x>high-room:
                if not ok(len(past)+1,z+x+b):continue
                put(x);put(b);A.remove(b)
            else:put(x)
            A.remove(x)
            break
        else:raise AssertionError('transition')
    P=[x for x in A if x>0]
    Q=[x for x in A if x<0]
    for last in R:
        trial={n-1-j:e-last+y for j,y in enumerate(accumulate([-x for x in Q[::-1]],initial=0))}
        if all(z!=e and ok(i,z) for i,z in trial.items()):
            future.update(trial);R.remove(last);break
    else:raise AssertionError('terminal label')
    def take_filler(allow_positive=False):
        z=past[-1]
        for x in R:
            advance=allow_positive and z+x<=e
            at=len(past)+int(advance)
            y=z+x+(P[0] if advance else 0)
            tests=[(at,y)]
            if len(P)>int(advance):tests.append((at+1,y+P[int(advance)]))
            tests.extend((at+i,y+v) for i,v in enumerate(accumulate(Q),1))
            def prechecked(i,v):
                if not ok(i,v):return False
                if advance and i-at+1 in L and v==z+P[0]:return False
                return True
            if all(prechecked(i,v) for i,v in tests):
                if advance:put(P.pop(0))
                put(x); R.remove(x)
                return advance
        raise AssertionError('filler labels exhausted')
    take_filler()
    while P:
        if past[-1]<=e and take_filler(True):continue
        assert past[-1]>e
        put(Q.pop(0))
        while past[-1]>high-room:put(Q.pop(0))
        take_filler()
    mass=sum(R)+last
    while past[-1]+mass>high:put(Q.pop(0))
    assert len(R)>=14*t
    mark=[set() for _ in range(len(R)+1)]
    at=len(past)-1
    z=past[-1]
    for i in range(1,len(R)):
        for d in L:
            j=at+i-d
            if 0<=j<=at:mark[i].add(past[j]-z)
            j=at+i+d
            if j>=at+len(R) and j in future:mark[i].add(future[j]-z)
    # Only the actual suffix remains designated.
    future={i:x for i,x in future.items() if i>=at+len(R)}
    for x in rank_order(R,mark):put(x)
    for x in Q:put(x)
    put(last)
    ans=[-x for x in word[::-1]] if back else word
    verify(ans,U,m,s,L)
    counts['backward' if back else 'forward']+=1

def tests():
    for t in [1,2,3,5,7]:
        K,H,*_=constants(t)
        m=H**2*4
        for back in [True,False]:
            for i in range(12):
                R=rng.sample(range(1,2*H+1),H)
                if back:R=[-x for x in R]
                A=rng.sample(range(m//3,m),2*K)
                B=[-x for x in rng.sample(range(m//3,m),2*K)]
                if sum(R+A+B)<=0:
                    A,B=[-x for x in B],[-x for x in A]
                U=R+A+B
                while sum(U)<=0:
                    x=rng.randrange(3*H,m//3)
                    if x not in U:U.append(x)
                if i%3==0 and sum(U)>m+9:U.append(-m-4)
                L=set(range(2,t+2)) if i%2 else set(rng.sample(range(1,len(U)),t))
                small(U,m,L,back)
    print(dict(counts))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    tests()

