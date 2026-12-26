"""Construct and check bounded paths for n >= 28H and n >= 24H.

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


def designated(C):
    """Separate designated labels for the two signs of the second crossing edge."""
    return [next(x for x in C if (x > 0) == bit) for bit in (False, True)]


def window(pool, C, p, M, W, stats, restricted):
    """Draw 23q or 27q labels from the sorted global T pools, choosing the sign by height."""
    q = len(C)
    K = 2*q-2
    pair = designated(C)
    used = [0, 0]
    A, candidates = [], []
    z = p
    a = min(map(abs,C))
    required = 3*q-1+(q+1)//2 if restricted else 5*q-1
    for i in range((23 if restricted else 27)*q):
        sig = z <= M
        if not pool[sig]:
            sig = not sig
        R = pool[sig]
        used[sig] += 1
        if used[sig] <= K:
            x = R.pop(0)
            passed = False
        else:
            u = pair[sig]
            y = A[-1]
            start = z-y
            bans = {-pair[not sig]}
            if 0 <= start-u <= W:
                P = initial_path(C, u, start, M, W)
                for v in vertices(start, P):
                    for t in (v-start+u, v-start+u-y, v-start-y):
                        if restricted:
                            # The original edge and the candidate must both cross.
                            if (t > 0) != sig or not 0 <= z+t <= W:
                                continue
                            if not ((start > W-a and z < a and z+t > W-a) or
                                    (start < a and z > W-a and z+t < a)):
                                continue
                        bans.add(t)
            assert len(bans) <= required-K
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
        yes = rank > K and used[sig]-rank >= required
        assert not yes or passed
        good.append(yes)
    return A, good


def centers(A, good, q):
    """Find an adjacent opposite-sign pair, or good single-edge candidates."""
    K = 2*q-2
    restricted = len(A)==23*q
    required = 3*q-1+(q+1)//2 if restricted else 5*q-1
    lo,hi = 4*q, len(A)-(4*q if restricted else 5*q-1)
    assert hi-lo == (15*q if restricted else 18*q+1)
    bad = good[lo:hi].count(False)
    assert bad <= K+required
    pairs = [i for i in range(lo, hi-1) if good[i] and good[i+1] and A[i]*A[i+1]<0]
    if pairs:
        return pairs, []
    # In the absence of an opposite-sign pair, every run is monochrome.
    # Only a first or last step in a run can fail an eligibility test.
    before = [0, 0]
    total = [sum(x<0 for x in A), sum(x>0 for x in A)]
    eligible = []
    left_fail = right_fail = 0
    for i,x in enumerate(A):
        sig = x>0
        before[sig] += 1
        if not (lo <= i < hi and good[i]):
            continue
        left = (i>lo and good[i-1]) or before[not sig] >= K
        right = (i+1<hi and good[i+1]) or total[not sig]-before[not sig] >= K
        left_fail += not left
        right_fail += not right
        if left and right:
            eligible.append(i)
    assert max(left_fail,right_fail) <= K
    assert len(eligible) > bad+1
    assert any(i+1==j and A[i]*A[j]>0 for i,j in zip(eligible,eligible[1:]))
    return [], eligible


def single(C, u, A, p, i, M, W, K, stats):
    """Keep p fixed and use a smaller same-sign label in place of A[i]."""
    x = A[i]
    P = initial_path(C, u, p, M, W)
    seen = set(vertices(p, P))
    assert len(seen) == len(C)
    options = sorted((t for t in A[i+1:] if t*x > 0 and abs(t) < abs(x)), key=abs)
    assert len(options) >= K
    # In the p+t-u test neither endpoint of P can be hit. In the p+t
    # test neither p nor the first landing of P can be hit.
    rejected = [t for t in options[:K] if p+t-u in seen or p+t in seen]
    assert len(rejected) <= 2*len(C)-4
    for t in options[:K]:
        if t in rejected:
            stats['reselection rejections'] += 1
            continue
        right = A[i:]
        right.remove(t)
        assert len(fits(right, p+t, W)) >= K
        assert len(fits(A[:i], W-p, W)) >= K
        return A[:i], P+[t, u], right
    raise AssertionError('All reselected labels failed')


def install(C, A, p, good, M, W, stats, rng):
    q = len(C)
    K = 2*q-2
    u0 = min(C, key=abs)
    a = abs(u0)
    Z = vertices(p, A)
    pairs,eligible = centers(A, good, q)
    if pairs:
        stats['adjacent opposite signs'] += 1
        j = pairs[0] if rng is None else rng.choice(pairs)
        choices = [j, j+1]
    else:
        stats['same-sign run'] += 1
        choices = eligible
    legal = [(i, rev) for i in choices for rev in (False,True)
             if all(0 <= v+(u0 if rev else -u0) <= W for v in Z[i:i+2])]
    if legal:
        i,rev = legal[0] if rng is None else rng.choice(legal)
        x = A[i]
        assert sum(t*x>0 and abs(t)<abs(x) for t in A[:i]) >= K
        assert sum(t*x>0 and abs(t)<abs(x) for t in A[i+1:]) >= K
        if not rev:
            stats['single forward'] += 1
            return single(C, u0, A, Z[i], i, M, W, K, stats)
        stats['single reverse'] += 1
        R, B, L = single(C, u0, A[::-1], W-Z[i+1], len(A)-i-1, M, W, K, stats)
        return L[::-1], B[::-1], R[::-1]
    assert pairs
    y,x = A[j:j+2]
    for i in (j, j+1):
        assert min(Z[i:i+2]) < a and max(Z[i:i+2]) > W-a
    u = designated(C)[x>0]
    assert y != -u and x*u > 0 and y*x<0
    P = initial_path(C, u, Z[j], M, W)
    B = P+[x, y, u]
    seen = set(vertices(Z[j], P))
    tail = vertices(Z[j]-u, [x, y, u])[1:]
    assert len(set(tail)) == 3 and seen.isdisjoint(tail)
    assert min(tail) >= 0 and max(tail) <= W
    stats['double trough' if u > 0 else 'double peak'] += 1
    stats['double with nonminimum label'] += abs(u)>a
    return A[:j], B, A[j+2:]


def side(A, p, F, q, M, W, stats):
    """F lists the internal vertices starting nearest the active endpoint."""
    assert len(A) >= 4*q and q <= len(F) <= q+1
    assert len(fits(A, p, W)) >= 2*q-2
    A = list(A)
    out = []
    z = p
    while len(out) < q-1:
        d = len(out)+1
        choices = fits(A, z, W)
        assert len(choices) > (q-d)+(q-d-1)
        if 2*len(choices) < len(A):
            stats['turn below half'] += 1
        plus = [x for x in A if x > 0]
        minus = [x for x in A if x < 0]
        small = min((plus, minus), key=lambda S: (len(S), not fits(S, z, W)))
        w = max(small, key=abs, default=None)
        # Try a forbidden landing first when available, then large magnitudes
        # to exercise the rejection and restoration branches.
        for x in sorted(choices, key=lambda t: (z+t in F[:q-d], abs(t)), reverse=True):
            if z+x in F[:q-d]:
                stats['first rejections'] += 1
                continue
            rest = [t for t in A if t != x]
            moves = [x]
            if d < q-1 and 2*len(fits(rest, z+x, W)) < len(rest):
                assert w is not None and w in fits(rest, z+x, W)
                if z+x+w in F[:q-d-1]:
                    stats['second rejections'] += 1
                    continue
                moves.append(w)
                stats['restorations'] += 1
            break
        else:
            raise AssertionError('No legal turn')
        for x in moves:
            z += x
            assert z not in F[:q-1-len(out)] and 0 <= z <= W
            A.remove(x)
            out.append(x)
        if len(out) < q-1:
            assert 2*len(fits(A, z, W)) >= len(A)
    return out+bounded(A, z, M, W)


def solve(U, m, cycles, stats=None, rng=None, restricted=False):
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
    assert len(U) >= (24 if restricted else 28)*len(marked)
    T = set(U)-set(marked)
    pool = [sorted((x for x in T if (x > 0) == bit), key=abs) for bit in (False, True)]
    out = []
    p = m
    for C in cycles:
        q = len(C)
        A, good = window(pool, C, p, M, W, stats, restricted)
        L,B,R = install(C, A, p, good, M, W, stats, rng)
        assert sorted(L+B+R) == sorted(A+list(C))
        assert sorted(set(B) & set(C)) == sorted(C)
        h = vertices(p+sum(L), B)
        assert min(h) >= 0 and max(h) <= W and len(set(h)) == len(h)
        F = h[1:-1]
        left = side(L, W-h[0], [W-z for z in F], q, M, W, stats)[::-1]
        right = side(R, h[-1], F[::-1], q, M, W, stats)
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
    stats['at equality'] += len(U) == (24 if restricted else 28)*len(marked)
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


def trials(restricted=False):
    factor = 23 if restricted else 27
    rng = Random(475)
    stats = Counter()

    def run(cycles, T, d, m=None, vary=True, seed=None):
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
        solve(U, m, cycles, stats, Random(seed) if seed is not None else rng if vary else None, restricted)

    # Direct zero-free tests, including highly asymmetric labels.
    run([], [1], 3)
    run([], [10001, -8999, 1], 1000)
    # A residue-zero extra deliberately hits a filtered value. Another forces
    # a collision in the side ordering. The second scenario uses +3d for an
    # internal contact in a reselected single-edge block.
    d = 10**9
    for x in (2, 3):
        T = list(range(1, 5))+[d*x]+[i*d+1 for i in range(4, 80)]
        run([[-2*d, -3*d, 5*d]], T, d, vary=False)
    # Force a second-rank rejection. Most positives have size near 3200d
    # and most negatives have magnitude near 4900d. Two extra labels in
    # the zero-residue core sum to minus the smallest positive cycle label.
    d = 82
    coeff = list(range(3176,3225))+[-4900-x for x in range(-16,17) if x]
    x,y = 3224, -4916
    u = -x-y
    C = [u*d,2100*d,(-2100-u)*d]
    T = [d*t+(t not in (x,y)) for t in coeff]
    for seed in range(12):
        run([C], T, d, seed=seed)
    # Force pairs of hard crossings with either orientation of u.
    # On the first K pairs the negative magnitudes exceed the positives.
    # The next K pairs compensate exactly. The first K good-region pairs
    # encountered from the high-magnitude end therefore have deep troughs.
    for q in (2, 4):
        for sign in (-1, 1):
            for shift in (1, 2, 3, 4, 5):
                K = 2*q-2
                A = [100000+11*i for i in range(factor*q//2)]
                N = [v+(shift if i<K else -shift if i<2*K else 0) for i,v in enumerate(A)]
                d = factor*q+1
                a = A[-1]+2
                C = [a, -a] if q == 2 else [a+3, a, -a-2, -a-1]
                T = [d*x+1 for x in A]+[-d*x+1 for x in N]
                run([[sign*d*x for x in C]], T, d, (a+5)*d, vary=True)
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
    for j in range(800):
        template = templates[j % len(templates)]
        H = sum(map(len, template))
        n = factor*H+(0 if j%3 else rng.randrange(1, 76))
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
            n = factor*q
            d = n+s
            C = [d*x for x in range(1, q)]+[-d*q*(q-1)//2]
            pos = rng.sample(range(5, 5000), (n-1)//2)
            coeff = pos+[-x for x in pos]+([1] if n%2 else [2, -1])
            T = [d*x-1 for x in coeff]
            assert len(T) == n and sum(T) == s
            run([C], T, d)
    for name in ('single forward', 'single reverse', 'double trough', 'double peak',
                 'restorations', 'filtered candidates', 'reselection rejections',
                 'first rejections', 'second rejections', 'multiple windows', 'double with nonminimum label'):
        if not restricted or name in ('single forward','single reverse','double trough',
                                      'double peak','multiple windows','double with nonminimum label'):
            assert stats[name], (name, stats)
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    from sys import argv
    trials('--restricted' in argv)

