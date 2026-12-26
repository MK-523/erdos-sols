"""Small direct checks of the explicit orders in Valley.md."""
from itertools import accumulate
from collections import Counter

def V(X):
    return list(accumulate(X,initial=0))
def neg(X):
    return [-x for x in X]
def zig(T):
    return [x if i%2==0 else -x for i,x in enumerate(T)]

def test(T,s):
    M=T[0];W=zig(T);A=set(V(W))
    def check(name,X):
        m=max(M,s)
        Z=V(X)
        assert sorted(X)==sorted(T+neg(T)+[s])
        assert len(Z)==len(set(Z)) and min(Z)>=-m and max(Z)<=m+s and Z[-1]==s,(name,T,s,X,Z)
        counts[name]+=1
    def arms(name,P,Q):
        check(name,P[::-1]+[s]+neg(Q[::-1]))
    if s not in A:
        U=zig(T[1:])
        check('absent',[-M,s]+U+[M]+neg(U[::-1]))
        return
    j=V(W).index(s)
    if j<len(W):
        if j%2:arms('peak',W,W);return
        C,H=W[:j],W[j:]
        t=sum(H)
        if not any(t-v in A for v in A):arms('valley sum',W,W)
        if max(V(H))<s and all(s-v not in V(C) for v in V(H)[1:]):
            U=C+neg(H);arms('reflected valley',U,U)
        return
    if M-s not in A:check('interchange',W[:0:-1]+[s,M]+neg(W[::-1]))
    if j%2:return
    b=T[-1]
    if M-b not in A and abs(M-s-b) not in A:
        check('triple',W[:0:-1]+[b,s,M]+neg(W[-2::-1]))
    e=[a-b for a,b in zip(T[::2],T[1::2])]
    if len(e)>1 and e[0]*2>=s:
        U=W[2:][::-1]
        arms('large first',[M]+U+[-M],[T[1]]+U+[-T[1]])
    for i in range(1,len(e)-1):
        if e[i]<min(e[i-1],e[i+1]):
            U=W[:]
            U[2*i:2*i+2]=[T[2*i+1],-T[2*i]]
            arms('local minimum',U,U)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    counts=Counter()
    for mask in range(1,1<<13):
        T=[i+1 for i in range(12,-1,-1) if mask>>i&1]
        for s in range(1,14):
            if s not in T:test(T,s)
    print(dict(counts))
    print(sum(counts.values()))
