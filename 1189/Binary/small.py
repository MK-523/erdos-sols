"""Evaluate the two popcounts without listing sets of moduli.

Requires Python 3.10+. The full k=5 problem has maximum modulus 12.
See README.md for the point reduction specific to the pool 2,...,12.
"""
from collections import Counter
from math import comb

POOL = tuple(range(2, 13))


def profiles(length, folded):
    """Group identical residue counts with their exact signed masses."""
    result = Counter()
    for mask in range(1 << length):
        t = [i for i in range(length) if mask & (1 << i)]
        h = tuple(0 if folded and 12 % d else len({x % d for x in t}) for d in POOL)
        result[h] += (-1) ** len(t)
    return [(h, a) for h, a in result.items() if a]


def coefficient(k, m, h, s):
    # Multiply linear factors and keep degrees 0..k. The address weight
    # is just a binary shift, even when the resulting integer is huge.
    coeff = [1] + [0] * k
    for i, (d, missing) in enumerate(zip(POOL, h)):
        for j in range(min(i + 1, k), 0, -1):
            coeff[j] += (coeff[j - 1] * (d + s - missing)) << (2 * m * 2**d)
    return coeff[k]


def compute(k, rows):
    m = (k + 1) ** 2
    u, v = (sum(a * coefficient(k, m, h, s) for h, a in rows) for s in (1, 2))
    assert 0 <= u <= v
    one = (1 << m) - 1
    p, q = (one * u).bit_count(), (one * (v - u)).bit_count()
    assert p >= q and p % m == q % m == 0
    return p // m, q // m, (p - q) // m


def main():
    folded = profiles(12, True)
    # An unfolded check uses all 65,536 subsets of the k=4 interval.
    assert compute(4, profiles(16, False)) == compute(4, folded) == (0, 0, 0)
    print("k=4   full window agrees with folded window")
    print("pool 2..12   k   covering   reducible   irreducible")
    for k in range(5, 12):
        a, b, c = compute(k, folded)
        print(f"             {k:2}      {a:2}          {b:2}           {c}")
        # An independent check uses the known unique irreducible set in
        # this pool. Each of its supersets is obtained by adding 0..6 rows.
        assert a == comb(6, k - 5) and c == int(k == 5)


if __name__ == "__main__":
    main()
