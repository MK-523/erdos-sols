"""Independent global coefficient check on the six divisors in V.

Compute the first two moments of Z1 and Z2-Z1, without iterating subsets
of the modulus pool. They suffice on this particular example. In general
the polynomial used in the theorem can need much higher moments.
"""
from collections import Counter
from itertools import product

V = (2, 3, 4, 6, 12, 24)


def elementary(weights, k):
    coeff = [1] + [0] * k
    for w in weights:
        for i in range(k, 0, -1):
            coeff[i] += w * coeff[i - 1]
    return coeff[k]


def incidence():
    # For k = 5,6 the interval [0,2^k) contains a full period of 24.
    # Collapse duplicate residues mod 24, then group the two points
    # x, x+12. A nonempty selection has signed weight -1 and signed
    # first moment -1-1+2 = 0. Only the modulus 24 distinguishes them,
    # and its factor is linear, so the 24-coordinate uses hole count 0.
    weights = Counter()
    for t in range(1 << 12):
        points = [x for x in range(12) if t >> x & 1]
        h = tuple(len({x % d for x in points}) for d in V[:-1]) + (0,)
        weights[h] += (-1) ** len(points)
    return weights


def expansion(weights, gap):
    for h, mass in weights.items():
        for s, sign in ([(2, 1), (1, -1)] if gap else [(1, 1)]):
            yield sign * mass, tuple(d + s - r for d, r in zip(V, h))


def moments(terms, k):
    m1 = sum(c * elementary(w, k) for c, w in terms)
    m2 = sum(c * b * elementary((x * y for x, y in zip(w, v)), k)
             for (c, w), (b, v) in product(terms, repeat=2))
    return m1, m2


def main():
    weights = incidence()
    for k, expected in [(5, ((24, 576), (0, 0))), (6, ((600, 360000), (24, 576)))]:
        ordinary, gap = [moments(list(expansion(weights, g)), k) for g in (False, True)]
        assert (ordinary, gap) == expected
        # Each vector of nonnegative counts has sum^2 = sum of squares.
        # Thus each has at most one positive entry. Gap support is
        # contained in ordinary support. Subtract the two support sizes.
        assert all(m1**2 == m2 for m1, m2 in (ordinary, gap))
        count = int(ordinary[0] > 0) - int(gap[0] > 0)
        print(f"k={k}  Z1 moments={ordinary}  gap moments={gap}  count in V={count}")


if __name__ == "__main__":
    main()
