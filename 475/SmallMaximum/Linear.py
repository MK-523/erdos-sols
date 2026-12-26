"""Construct and check bounded paths for n >= 200H.

H is the maximum cardinality of a zero-sum subset.  The routine solve
accepts a partition of such a subset into minimal zero-sum sets and
assembles a path, then checks the actual output independently.  The
test generator certifies maximality by modular reduction and exhaustive
subset sums on the remaining small core.  Run with assertions enabled.
"""
from collections import Counter
from itertools import accumulate
from random import Random


def vertices(p, word):
    return list(accumulate(word, initial=p))


def bounded(A, p, M, W):
    """Any legal endpoint. Positive steps <= W-M, negative magnitudes <= M."""
    signs = [[x for x in A if (x > 0) == bit] for bit in (False, True)]
    out = []
    for _ in range(len(A)):
        take = p <= M
        x = (signs[take] or signs[not take]).pop()
        out.append(x)
        p += x
        assert 0 <= p <= W
    return out


def fits(A, p, W):
    return [x for x in A if 0 <= p+x <= W]


def initial_path(C, u, p, M, W):
    P = bounded([x for x in C if x != u], p, M, W)
    assert sum(P) == -u
    return P


def window(pool, C, p, M, W, stats):
    """Draw 199q labels from the sorted global T pools, choosing the sign by height."""
    q = len(C)
    K = 8*q
    u = min(C, key=abs)
    used = [0, 0]
    A, candidates = [], []
    z = p
    for i in range(199*q):
        sig = z <= M
        if not pool[sig]:
            sig = not sig
        R = pool[sig]
        used[sig] += 1
        if used[sig] <= K:
            x = R.pop(0)
            passed = False
        else:
            y = A[-1]
            start = z-y
            bans = {abs(u) if sig else -abs(u)}
            if 0 <= start-u <= W:
                P = initial_path(C, u, start, M, W)
                for v in vertices(start, P):
                    bans.update((v-start+u, v-start+u-y, v-start-y))
            assert len(bans) <= 3*q+1
            j = len(R)-1
            while j >= 0 and R[j] in bans:
                stats['filtered candidates'] += 1
                j -= 1
            passed = j >= 0
            if not passed:
                stats['filter exhausted'] += 1
            x = R.pop(j)
        z += x
        assert 0 <= z <= W
        candidates.append((sig, used[sig], passed))
        A.append(x)
    good = []
    for sig, rank, passed in candidates:
        yes = rank > K and used[sig]-rank >= K+3*q+1
        assert not yes or passed
        good.append(yes)
    assert good.count(False) <= 39*q
    # i, i+1, i+2 are the middle three of five consecutive good steps.
    starts = [i for i in range(1, len(A)-3) if all(good[i-1:i+4])]
    assert starts
    return A, starts


def single(C, u, A, p, i, M, W, K, stats):
    """Keep the starting height of step i fixed. The preceding piece is unchanged."""
    x = A[i]
    P = initial_path(C, u, p, M, W)
    seen = set(vertices(p, P))
    assert len(seen) == len(C)
    options = sorted((t for t in A[i+1:] if t*x > 0 and abs(t) < abs(x)), key=abs)
    assert len(options) >= K
    for t in options[:K]:
        if p+t-u in seen or p+t in seen:
            stats['reselection rejections'] += 1
            continue
        right = A[i:]
        right.remove(t)
        assert len(fits(right, p, W)) >= K-2
        assert len(fits(right, p+x, W)) >= K-2
        assert len(fits(right, p+t, W)) >= K//2-1
        return A[:i], P+[t, u], right
    raise AssertionError('All reselected labels failed')


def install(C, A, p, i, M, W, stats, prefer_reverse=False):
    """Install one C on the chosen triple of edges without changing window endpoints."""
    q = len(C)
    K = 8*q
    u = min(C, key=abs)
    a = abs(u)
    Z = vertices(p, A)
    for j in range(i-1, i+4):
        x = A[j]
        assert sum(t*x > 0 and abs(t) < abs(x) for t in A[:j]) >= K
        assert sum(t*x > 0 and abs(t) < abs(x) for t in A[j+1:]) >= K
    for j in range(i, i+4):
        assert len(fits(A[:j], W-Z[j], W)) >= K
        assert len(fits(A[j:], Z[j], W)) >= K
    for rev in (prefer_reverse, not prefer_reverse):
        delta = u if rev else -u
        for j in range(i, i+3):
            if all(0 <= v+delta <= W for v in Z[j:j+2]):
                if not rev:
                    stats['single forward'] += 1
                    return single(C, u, A, Z[j], j, M, W, K, stats)
                stats['single reverse'] += 1
                R, B, L = single(C, u, A[::-1], W-Z[j+1], len(A)-j-1, M, W, K, stats)
                return L[::-1], B[::-1], R[::-1]
    # Every edge crosses between opposite extreme regions. Use the trough
    # when u is positive and the peak when u is negative.
    for j in range(i, i+3):
        assert min(Z[j:j+2]) < a and max(Z[j:j+2]) > W-a
    j = next(j for j in (i, i+1) if A[j]*u < 0)
    y,x = A[j:j+2]
    assert abs(y) != a and x*u > 0
    P = initial_path(C, u, Z[j], M, W)
    B = P+[x, y, u]
    seen = set(vertices(Z[j], P))
    tail = vertices(Z[j]-u, [x, y, u])[1:]
    assert len(set(tail)) == 3 and seen.isdisjoint(tail)
    assert min(tail) >= 0 and max(tail) <= W
    stats['double trough' if u > 0 else 'double peak'] += 1
    return A[:j], B, A[j+2:]


def side(A, p, F, q, M, W, stats):
    """Build the first q moves outwards, then fill to the fixed side endpoint."""
    assert len(A) >= 8*q and len(F) <= q+1
    assert len(fits(A, p, W)) >= 4*q-1
    A = list(A)
    out = []
    z = p
    while len(out) < q:
        choices = fits(A, z, W)
        assert len(choices) > 2*len(F)
        if 2*len(choices) < len(A):
            stats['turn below half'] += 1
        plus = [x for x in A if x > 0]
        minus = [x for x in A if x < 0]
        small = min((plus, minus), key=lambda S: (len(S), not fits(S, z, W)))
        w = max(small, key=abs, default=None)
        for x in reversed(choices):
            if z+x in F:
                stats['first rejections'] += 1
                continue
            rest = [t for t in A if t != x]
            moves = [x]
            if len(out)+1 < q and 2*len(fits(rest, z+x, W)) < len(rest):
                assert w is not None and w in fits(rest, z+x, W)
                if z+x+w in F:
                    stats['second rejections'] += 1
                    continue
                moves.append(w)
                stats['restorations'] += 1
            break
        else:
            raise AssertionError('No legal turn')
        for x in moves:
            z += x
            assert z not in F and 0 <= z <= W
            A.remove(x)
            out.append(x)
        if len(out) < q:
            assert 2*len(fits(A, z, W)) >= len(A)
    return out+bounded(A, z, M, W)


def solve(U, m, cycles, stats=None, rng=None):
    """Use certified minimal cycles whose union has maximum size H."""
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    if stats is None:
        stats = Counter()
    U = list(U)
    s = sum(U)
    M,W = m+s, 2*m+s
    assert m >= 1 and s >= 1 and min(U) >= -M and max(U) <= m
    assert len(set(U)) == len(U) and 0 not in U
    marked = [x for C in cycles for x in C]
    assert all(len(C) >= 2 and sum(C) == 0 for C in cycles)
    assert len(set(marked)) == len(marked) and set(marked) <= set(U)
    assert len(U) >= 200*len(marked)
    T = set(U)-set(marked)
    pool = [sorted((x for x in T if (x > 0) == bit), key=abs) for bit in (False, True)]
    out = []
    p = m
    for C in cycles:
        q = len(C)
        A, starts = window(pool, C, p, M, W, stats)
        i = rng.choice(starts) if rng is not None else starts[0]
        reverse = rng.choice([True, False]) if rng is not None else False
        L,B,R = install(C, A, p, i, M, W, stats, reverse)
        assert sorted(L+B+R) == sorted(A+list(C))
        assert sorted(set(B) & set(C)) == sorted(C)
        h = vertices(p+sum(L), B)
        assert min(h) >= 0 and max(h) <= W and len(set(h)) == len(h)
        F = set(h[1:-1])
        left = side(L, W-h[0], {W-z for z in F}, q, M, W, stats)[::-1]
        right = side(R, h[-1], F, q, M, W, stats)
        out.extend(left+B+right)
        p += sum(A)
        stats['windows'] += 1
    out.extend(bounded(pool[0]+pool[1], p, M, W))
    # Independent check in the original [-m, m+s] coordinates.
    assert sorted(out) == sorted(U)
    h = vertices(0, out)
    assert h[-1] == s and min(h) >= -m and max(h) <= M
    assert len(set(h)) == len(h)
    stats['paths'] += 1
    stats['at equality'] += len(U) == 200*len(marked)
    stats['multiple windows'] += len(cycles) >= 2
    stats['unit total'] += s == 1
    stats['largest H'] = max(stats['largest H'], len(marked))
    return out


def zero_sizes(A):
    """Bit i represents an attainable cardinality at each attainable sum."""
    reach = {0: 1}
    for x in A:
        for z,v in list(reach.items()):
            reach[z+x] = reach.get(z+x, 0) | (v << 1)
    return reach[0]


def trials():
    rng = Random(475)
    stats = Counter()

    def run(cycles, T, d, m=None, vary=True):
        C = [x for B in cycles for x in B]
        U = C+T
        assert all(x % d == 0 for x in C)
        assert min(sum(x % d for x in U), sum(-x % d for x in U)) < d
        # Any zero-sum subset uses only labels divisible by d.
        assert zero_sizes([x//d for x in U if x % d == 0]).bit_length()-1 == len(C)
        for B in cycles:
            assert zero_sizes([x//d for x in B]) == 1+(1 << len(B))
        if m is None:
            m = max(max(U), -min(U)-sum(U))
        solve(U, m, cycles, stats, rng if vary else None)

    # Direct zero-free tests, including highly asymmetric labels.
    run([], [1], 3)
    run([], [10001, -8999, 1], 1000)
    # A residue-zero extra deliberately hits a filtered value. Another forces
    # a collision in the side ordering. The second scenario uses +3d for an
    # internal contact in a reselected single-edge block.
    d = 10**9
    for x in (2, 3):
        T = list(range(1, 25))+[d*x]+[i*d+1 for i in range(4, 576)]
        run([[-2*d, -3*d, 5*d]], T, d, vary=False)
    # Force the three hard crossings with either orientation of u.
    # On the first K pairs the negative magnitudes exceed the positives.
    # The next K pairs compensate exactly. The first K good-region pairs
    # encountered from the high-magnitude end therefore have deep troughs.
    for q in (2, 4):
        for sign in (-1, 1):
            for shift in (1, 2, 3, 4, 5):
                K = 8*q
                A = [100000+11*i for i in range(199*q//2)]
                N = [v+(shift if i<K else -shift if i<2*K else 0) for i,v in enumerate(A)]
                d = 199*q+1
                a = A[-1]+2
                C = [a, -a] if q == 2 else [a, a+3, -a-1, -a-2]
                T = [d*x+1 for x in A]+[-d*x+1 for x in N]
                run([[sign*d*x for x in C]], T, d, (a+5)*d, vary=False)
    # Mixed signs, a variety of cycle lengths, one to several windows,
    # boundary and slack cases. Mirrored coefficient pairs give very small
    # totals relative to their largest magnitudes.
    templates = [
        [[1,-1]],
        [[-51,51]],
        [[5,7,-12]],
        [[-5,-7,12],[3,-3]],
        [[2,4,5,-11],[-3,-7,10]],
        [[-21,-22,-24,32,35]],
        [[1,-1],[2,-2],[3,-3],[4,-4],[5,-5]],
        [[-9,-11,-13,33],[6,-6],[-4,-8,12]],
    ]
    for j in range(120):
        template = templates[j % len(templates)]
        H = sum(map(len, template))
        n = 199*H+(0 if j%3 else rng.randrange(1, 76))
        d = n+1
        scale = rng.randrange(1, 2000)
        cycles = [[x*d*scale for x in C] for C in template]
        for C in cycles:
            rng.shuffle(C)
        rng.shuffle(cycles)
        if j%4 in (0, 1):
            pos = rng.sample(range(10000, 100000), n//2)
            coeff = pos+[-x for x in pos]+([0] if n%2 else [])
        elif j%4 == 2:
            coeff = rng.sample(range(-8000, 8001), n)
            if sum(coeff)<0:
                coeff = [-x for x in coeff]
        else:
            coeff = rng.sample(range(-2*n, n), n-1)
            coeff.append(1+max(2*n, -sum(coeff)))
        run(cycles, [x*d+1 for x in coeff], d)
    # Prescribed totals 1 and 2. Here all T labels are -1 modulo d, and
    # the integer coefficients have sum 1. Some instances use the exact
    # positive or negative magnitude bound in the theorem.
    for s in (1, 2):
        for q in range(2, 13):
            n = 199*q
            d = n+s
            C = [d*x for x in range(1, q)]+[-d*q*(q-1)//2]
            pos = rng.sample(range(5, 5000), (n-1)//2)
            coeff = pos+[-x for x in pos]+([1] if n%2 else [2, -1])
            T = [d*x-1 for x in coeff]
            assert len(T) == n and sum(T) == s
            run([C], T, d)
    for name in ('single forward', 'single reverse', 'double trough', 'double peak',
                 'restorations', 'filtered candidates', 'reselection rejections',
                 'first rejections', 'multiple windows'):
        assert stats[name], (name, stats)
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    trials()
