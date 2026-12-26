"""Check the two constructions using only Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import accumulate, combinations

events = Counter()


def heights(w):
    return list(accumulate(w, initial=0))


def legal(z):
    return -m <= z <= m+s


def path(V, F=(), start=0):
    # Independent exact search for the local band/avoidance lemmas.
    @cache
    def visit(rest):
        z = start + sum(V) - sum(rest)
        if not legal(z) or z in F:
            return None
        if not rest:
            return ()
        for x in sorted(rest, reverse=True):
            tail = visit(rest - {x})
            if tail is not None:
                return (x,) + tail
        return None
    w = visit(frozenset(V))
    return None if w is None else list(w)


def checked(U, w, case):
    assert sorted(w) == sorted(U), (U, w)
    v = heights(w)
    assert len(set(v)) == len(v) and all(map(legal, v)), (U, m, s, w, case)
    events[case] += 1


def sparse(W, A):
    F = {s-x for x in heights(A)}
    assert 0 < sum(W) <= m+s and 0 not in F and sum(W) not in F
    assert min(A) > max(W, default=0)
    w = path(W, F)
    assert w is not None
    return w


def positive_prefix(V, lower):
    P = sorted((x for x in V if x > 0), reverse=True)
    k = next(i for i, t in enumerate(heights(P)) if t >= lower)
    return P[:k], P[k:]


def common(U, h):
    V = U - {h}
    if h >= -m:
        checked(U, path(V, {s}) + [h], 'common ordinary')
        return
    b = -h
    A, rest = positive_prefix(V, b-m)
    if sum(A) != s:
        w = sparse(V - set(A), A)
        case = 'common large'
    elif b-rest[0] != s:
        d = rest[0]
        A = path(set(A[:-1] + [d]), {s-b+d}) + A[-1:]
        w = sparse(V - set(A), A)
        case = 'common extend'
    else:
        d, e = rest[:2]
        a = A[-1]
        A = A[:-1] + [d]
        w = sparse(V - set(A) - {a, e}, A) + [a, e]
        case = 'common replace'
    checked(U, A + [h] + w[::-1], case)


def ordinary_split(pairs, singles):
    L, R = set(), set()
    for x, y in pairs + [(x, 0) for x in sorted(singles)]:
        if (sum(L)-sum(R))*(x-y) > 0:
            x, y = y, x
        if x:
            L.add(x)
        if y:
            R.add(y)
    assert legal(sum(L)) and legal(sum(R))
    for X, Y in [(L, R), (R, L)]:
        for x, y in pairs:
            a, b = (x, y) if x in X else (y, x)
            if a >= -m and legal(sum(Y)-b):
                return X, Y, a, b
    if sum(L) > s:
        L, R = R, L
    while sum(R) > s:
        y = max(R & singles)
        assert y > 0
        R.remove(y)
        L.add(y)
    events['transfer'] += 1
    x, y = next((x, y) for x, y in pairs if min(x, y) >= -m)
    return (L, R, x, y) if x in L else (L, R, y, x)


def linked(U, pairs):
    singles = U.difference(*pairs)
    if any(min(p) >= -m for p in pairs):
        L, R, a, b = ordinary_split(pairs, singles)
        case = 'two ordinary'
    else:
        (a, b), *tail = sorted((tuple(sorted(p, reverse=True))
                                for p in pairs), reverse=True)
        W, A = set(), []
        if a < -m:
            A, _ = positive_prefix(U, -a-m)
            if sum(A) == s:
                A.insert(-1, max(U - set(A)))
            W = {x for x, y in tail}
        else:
            W = {x for x, y in tail if x < 0}
            W.update(p[i % 2] for i, p in enumerate(p for p in tail if p[0] > 0))
        for y in sorted(singles - set(A), reverse=True):
            if sum(W) >= -b-m:
                break
            assert y > 0
            W.add(y)
        assert -b-m <= sum(W) <= m+s
        R = W | {b}
        L = U - R
        if A:
            w = sparse(W, A)
            middle = path(L - set(A) - {a}, start=sum(A)+a)
            checked(U, A + [a] + middle + [b] + w[::-1], 'all large')
            return
        case = 'mixed'
    assert legal(sum(L)) and legal(sum(R)) and legal(sum(R)-b)
    w = path(R - {b}, {s})
    if w is None:
        x, y = next(p for p in pairs if a not in p)
        c, d = (x, y) if x in L else (y, x)
        if c >= -m:
            a, b = c, d
            events['switch'] += 1
        else:
            y = max(L & singles)
            L.remove(y)
            R.add(y)
            events['extra'] += 1
        w = path(R - {b}, {s})
    checked(U, [a] + path(L - {a}, start=a) + [b] + w[::-1], case)


def family(U, zeros):
    global s, m
    s = sum(U)
    m = max(max(U), -min(U)-s)
    events['positive inputs'] += 1
    if not zeros:
        return
    for h in set.intersection(*zeros):
        common(U, h)
    columns = {}
    for x in sorted(U):
        sig = tuple(i for i, Z in enumerate(zeros) if x in Z)
        if sig:
            columns.setdefault(sig, []).append(x)
    pairs = [tuple(v[:2]) for v in columns.values() if len(v) > 1]
    if len(pairs) >= 2 and all(any(x in Z for x, y in pairs) for Z in zeros):
        linked(U, pairs)
        if any(A & B for A, B in combinations(zeros, 2)):
            events['linked with overlapping minima'] += 1


def subsets(U):
    for k in range(1, len(U)+1):
        yield from combinations(U, k)


def main():
    # All positive-total subsets at the least legal m.
    universe = list(range(-8, 0)) + list(range(1, 9))
    minimal = []
    for v in subsets(universe):
        if sum(v) == 0 and not any(Z.issubset(v) for Z in minimal):
            minimal.append(set(v))
    for v in subsets(universe):
        if sum(v) > 0:
            U = set(v)
            family(U, [Z for Z in minimal if Z <= U])
    print('Exhaustive', dict(sorted(events.items())))

    events.clear()
    special = [
        {7, 5, 4, 3, -12},
        set(range(10, 121, 10)) | {-121, -129, -132, -138},
    ]
    for U in special:
        zeros = []
        for v in subsets(sorted(U)):
            if sum(v) == 0 and not any(Z.issubset(v) for Z in zeros):
                zeros.append(set(v))
        family(U, zeros)
    assert events['common replace'] and events['all large']
    print('Targeted', dict(sorted(events.items())))

    # Test the exact obstruction independently of the two constructions.
    global m, s
    count = failures = 0
    for v in subsets(list(range(-6, 0)) + list(range(1, 7))):
        if any(sum(t) == 0 for t in subsets(v)):
            continue
        P = [x for x in v if x > 0]
        B = [-x for x in v if x < 0]
        for m in range(max([1, *P]), 7):
            for s in range(1, 13):
                if not legal(sum(v)) or sum(v) == s or min(v) < -m-s:
                    continue
                obstruction = (len(B) == 1 and B[0] > m and sum(P) == s
                               and min(P) > m+s-B[0])
                assert (path(v, {s}) is None) == obstruction, (v, m, s)
                count += 1
                failures += obstruction
    print('Single mark checks', count, 'obstructions', failures)


if __name__ == '__main__':
    main()
