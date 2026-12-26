"""Exact check of Harborth's pinned counterexample and the binary cut test.

Run with Python 3.10 or newer. The two coefficients denote a+b*sqrt(3).
No dependencies. Assertions must be enabled.
"""
from collections import Counter, defaultdict
from itertools import combinations

def add(u, v):
    return u[0] + v[0], u[1] + v[1]

def sub(u, v):
    return u[0] - v[0], u[1] - v[1]

def mul(u, v):
    a, b = u
    c, d = v
    return a*c + 3*b*d, a*d + b*c

def delta(p, q):
    return sub(p[0], q[0]), sub(p[1], q[1])

def sqdist(p, q):
    x, y = delta(p, q)
    return add(mul(x, x), mul(y, y))

def det(p, q, r):
    x, y = delta(q, p)
    a, b = delta(r, p)
    return sub(mul(x, b), mul(a, y))

def rank(classes):
    basis = {}
    for segments in classes.values():
        for e in segments[1:]:
            row = e ^ segments[0]
            while row:
                bit = row.bit_length() - 1
                if bit not in basis:
                    basis[bit] = row
                    break
                row ^= basis[bit]
    return len(basis)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to check assertions.')
    z = (0, 0)
    pts = [((i, 0), (j, 0)) for i in (-1, 1) for j in (-1, 1)]
    for i in (-1, 1):
        pts.extend([((i, i), z), (z, (i, i))])
    assert len(set(pts)) == 8
    triples = [det(*t) for t in combinations(pts, 3)]
    assert len(triples) == 56 and z not in triples
    groups = defaultdict(list)
    for i, j in combinations(range(8), 2):
        groups[sqdist(pts[i], pts[j])].append((1 << i) | (1 << j))
    assert set(groups) == {(4, 0), (8, 0), (8, 4), (16, 8)}
    for i, p in enumerate(pts):
        c = Counter(sqdist(p, q) for q in pts if p != q)
        expected = ({(4, 0): 4, (8, 0): 1, (8, 4): 2} if i < 4 else
                    {(4, 0): 2, (8, 4): 4, (16, 8): 1})
        assert c == expected
    print('56 nonzero determinants, 3 distances at each pin, 4 globally')
    print('binary system rank', rank(groups))
