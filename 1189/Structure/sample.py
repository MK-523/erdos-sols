"""Executable companion to HyperTable and SimpleCut. Python 3.10+, standard library.
The Lean theorems are independent of this implementation. Small sizes only.
"""
import argparse
from collections import Counter
from functools import lru_cache
from math import isqrt, lcm, prod, log, log1p


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def periods(n):
    table = {(1,0)}
    for j in range(1, n+1):
        table |= {(N*(j-c+1),j) for N,c in table if prime(j-c+1)}
    return sorted(N for N,c in table)


def factors(N):
    p = 2
    ps = []
    while p*p <= N:
        while N % p == 0:
            ps.append(p)
            N //= p
        p += 1
    if N > 1:
        ps.append(N)
    return ps[::-1]


def divisors(ps):
    ds = {1}
    for p in ps:
        ds |= {d*p for d in ds}
    return sorted(ds - {1})


def minimal(edges):
    out = []
    for e in sorted(set(edges), key=int.bit_count):
        if not any((d & e) == d for d in out):
            out.append(e)
    return frozenset(out)


def partitions(bits, p):
    """Unordered partitions by the least element of each block."""
    if p == 1:
        if bits:
            yield (bits,)
        return
    if bits.bit_count() < p:
        return
    a = bits & -bits
    for parts in partitions(bits ^ a, p-1):
        yield (a, *parts)
    for parts in partitions(bits ^ a, p):
        for i in range(p):
            yield parts[:i] + (parts[i] | a,) + parts[i+1:]


def frontier(N):
    ps = factors(N)
    ds = divisors(ps)
    rem = Counter(ps)
    sweep = []
    for p in ps:
        r = p**rem[p]
        sweep.append((p,sum(1<<i for i,d in enumerate(ds) if d%r==0)))
        rem[p] -= 1

    @lru_cache(maxsize=150000)
    def recurse(i, graph):
        if not graph or i == len(sweep):
            return graph
        p, mask = sweep[i]
        D = 0
        for e in graph:
            D |= e & mask
        inactive = frozenset(e for e in graph if not e & D)
        if D.bit_count() < p:
            return recurse(i+1, inactive)
        children = set()
        for parts in partitions(D,p):
            products = frozenset([0])
            for part in parts:
                rows = [e for e in graph if (e & D) and not e & (D ^ part)]
                products = minimal(u | v for u in products for v in rows)
                if not products:
                    break
            children.add(minimal(inactive | products))
        return minimal(e for child in children for e in recurse(i+1,child))

    try:
        out = recurse(0, frozenset(1<<i for i in range(len(ds))))
        return {tuple(d for i,d in enumerate(ds) if e>>i & 1) for e in out}
    finally:
        recurse.cache_clear()


def greedy(n):
    """Exact item ordering and target, with a floating diagnostic for the area."""
    primes = [p for p in range(2,n+2) if prime(p)]
    h = Counter()
    t = 0
    D = 1
    A = 0.
    while t < n:
        p = 2
        for q in primes[1:]:
            j,i = h[q]+1, h[p]+1
            if (j+1)**(p-1)*i**(q-1) > j**(p-1)*(i+1)**(q-1):
                p = q
        w = min(p-1,n-t)
        i = h[p]+1
        A += w*log(D) + w*(w+1)/2*log1p(1/i)/(p-1)
        if w == p-1:
            D = D//i*(i+1)
            h[p] += 1
        t += w
    assert D == prod(i+1 for i in h.values())
    return D, (D-1)//n**(26*(isqrt(isqrt(n))+1)), A


def verify(nmax):
    families = {n:set() for n in range(1,nmax+1)}
    # Hall's inequality is strict for a nonempty digit support.
    for N in periods(nmax-1):
        if N == 1:
            continue
        cost = sum(p-1 for p in factors(N))
        if len(divisors(factors(N))) <= cost:
            continue
        for S in frontier(N):
            if S and cost < len(S) <= nmax and lcm(*S) == N:
                families[len(S)].add(S)
    print("k   I(k)   m(k)   M(k)   target  cutoff  area (float)")
    for n,family in families.items():
        peaks = [max(S) for S in family]
        D,L,A = greedy(n)
        print(n,len(family),min(peaks,default=None),max(peaks,default=None),
              D,L,round(A,5),sep="    ",flush=True)
        if n < 5:
            assert not family
        if 5 <= n:
            assert max(peaks)==3*2**(n-3)
        if n in (5,6,7,8):
            assert len(family)=={5:1,6:4,7:15,8:65}[n]
            assert min(peaks)=={5:12,6:24,7:36,8:36}[n]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("max_k",nargs="?",type=int,default=8)
    args=parser.parse_args()
    verify(args.max_k)
