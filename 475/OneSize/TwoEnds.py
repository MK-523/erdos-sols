"""Independent replay of the disjoint-zero-set construction in TwoEnds.md."""
from collections import Counter
from itertools import accumulate
from random import Random
from math import ceil

r = Random(475)
count = Counter()

def sizes(A):
    neg = -sum(x for x in A if x<0)
    center = 1 << neg
    sums = [center]+[0]*len(A)
    for k,x in enumerate(A):
        for i in range(k,-1,-1):
            sums[i+1] |= sums[i]<<x if x>0 else sums[i]>>(-x)
    return [i for i in range(1,len(A)+1) if sums[i] & center]
def bounded(A,z,m,s):
    A = list(A)
    ans = []
    while A:
        x = next((x for x in A if (x>0)==(z<=s)),A[0])
        z += x
        assert -m<=z<=m+s
        ans.append(x)
        A.remove(x)
    return ans

def solve(C,D,T,m):
    n = len(T)
    s = sum(T)
    assert 0<s and len(set(C+D+T)) == len(C+D+T) and not sizes(T)
    assert sum(C)==sum(D)==0 and 0 not in C+D+T
    assert min(C+D+T)>=-m-s and max(C+D+T)<=m
    Z = sizes(C+D+T)
    g,H = Z[0],Z[-1]
    assert all(y-x>=g for x,y in zip(Z,Z[1:]))
    Ls,Rs = sizes(C+T),sizes(D+T)
    c,d = len(C),len(D)
    assert (c,d) == (Ls[0],Rs[0])
    L,R = Ls[-1],Rs[-1]
    a,b = min(ceil(c/g),len(Ls)),min(ceil(d/g),len(Rs))
    assert n>=max(H+1,L+R+max(4*b-1,4*a-1-R))
    V = list(T)
    def segment(C,Z):
        opts = {}
        for positive in (True,False):
            u = next(t for t in C if (t>0)==positive)
            pre = bounded([t for t in C if t!=u],0,m,s)
            opts[positive] = pre,u
        def fits(z,V):
            return [x for x in V if -m<=z+x<=m+s]
        def bad(i,z,first):
            if i==1:return False
            pre,u = opts[first>0]
            A = list(accumulate(pre+[first]))
            return any(t==z and len(C)+i-j in Z for j,t in enumerate(A,1))
        P = []
        z = 0
        while len(P)<Z[-1]:
            F = fits(z,V)
            assert 2*len(F)>=len(V)
            pos,neg = [x for x in V if x>0],[x for x in V if x<0]
            small = min((pos,neg),key=lambda A:(len(A),not any(t in F for t in A)))
            w = max(small,key=abs) if small else None
            for x in F:
                first = P[0] if P else x
                test = len(P)+1
                if bad(test,z+x,first):
                    count['first rejections']+=1
                    continue
                rem = [u for u in V if u!=x]
                use = [x]
                if test<Z[-1] and 2*len(fits(z+x,rem))<len(rem):
                    assert w in fits(z+x,rem)
                    if bad(test+1,z+x+w,first):
                        count['second rejections']+=1
                        continue
                    count['restorations']+=1
                    use.append(w)
                break
            else: raise AssertionError((V,z,P,F,C))
            for x in use:
                P.append(x)
                z+=x
                V.remove(x)
        pre,u = opts[P[0]>0]
        return pre+[P[0],u]+P[1:]
    left = segment(C,Ls)
    right = segment(D,Rs)
    word = left+bounded(V,sum(left),m,s)+right[::-1]
    h = list(accumulate(word,initial=0))
    assert sorted(word)==sorted(C+D+T) and h[-1]==s
    assert -m<=min(h) and max(h)<=m+s and len(set(h))==len(h)
    count['paths']+=1

def trials():
    # A forced first rejection and a case with different arm sizes.
    solve([4,7,-11],[1000,2000,-3000],[-2,13]+list(range(17,24)),3000)
    solve([2,7,11,-20],[-1000,1000],list(range(21,30)),1000)
    # For these cases, residues guarantee that both cycles are minimal
    # and the only possible zero-sum sizes are g and 2g.
    for g in range(2,8):
        for k in range(200):
            n = 2*g+3+k%5
            k0 = n+1
            C,D = [],[]
            for A in (C,D):
                x = r.sample(range(1,30),g-1)
                x = [k0*(g*(i if r.randrange(2) else -i)+1) for i in x]
                A.extend(x+[-sum(x)])
                r.shuffle(A)
            T = [1+k0*t for t in r.sample(range(-75,76),n)]
            if sum(T)<=0:T = [2-x for x in T]
            if sum(T)<=0 or len(set(C+D+T))!=len(C+D+T):continue
            m = max(max(C+D+T),-min(C+D+T)-sum(T))
            solve(C,D,T,m)
    for k in range(1400):
        n = 7+k%4
        C,D = [1,-1],[3,-3]
        T = [1+2*(n+2)*t for t in r.sample(range(-15,16),n)]
        if sum(T)<0:T = [2-t for t in T]
        S = C+D+T
        if len(set(S))!=len(S) or sizes(S)!=[2,4]:continue
        solve(C,D,T,max(max(S),-min(S)-sum(T)))
    print(dict(count))

if __name__ == '__main__':trials()
