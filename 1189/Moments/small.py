"""Cross-check the signed formula and the two-skip test by direct counting."""
from functools import cache
from itertools import combinations
from math import prod

V = (2, 3, 4, 6, 12, 24)


def subsets(pool, limit):
    for k in range(limit + 1):
        yield from combinations(pool, k)


@cache
def residue_masks(n, d):
    return tuple(sum(1 << x for x in range(r, n, d)) for r in range(d))


def direct(S, n, s):
    # Keep each skip option distinct, even though they all cover zero points.
    options = [residue_masks(n, d) + (0,) * s for d in S]
    capacity = [0] * (len(S) + 1)
    for i in reversed(range(len(S))):
        capacity[i] = capacity[i + 1] + (n + S[i] - 1) // S[i]

    def count(i, missing):
        # A single residue class mod d covers at most ceil(n/d) points.
        if missing.bit_count() > capacity[i]:
            return 0
        if i == len(S):
            return int(missing == 0)
        return sum(count(i + 1, missing & ~mask) for mask in options[i])

    return count(0, (1 << n) - 1)


def check_pool(pool, limit, n):
    counts = {}
    for S in subsets(pool, limit):
        triple = tuple(direct(S, n, s) for s in range(3))
        z0, z1, z2 = triple
        # Smaller sets have already been counted with no skips.
        proper = any(counts[T][0] > 0 for T in subsets(S, len(S) - 1))
        assert z0 <= z1 <= z2 and (z0 > 0) == (z1 > 0)
        assert (z2 > z1) == proper, (S, triple, proper)
        assert (z2 == z1 > 0) == (z0 > 0 and not proper)
        counts[S] = triple
    return counts


def folded_rows():
    # Project T in [0,24) to U mod 12. Every d in V except 24 divides 12,
    # so T and U occupy the same residues mod d. For each occupied pair
    # {x, x+12}, picking left, right or both gives total sign -1-1+1 = -1
    # and signed size -1-1+2 = 0. Thus for fixed U the |T| term in the
    # single factor 24+s-|T| cancels. Only the constant 24+s survives.
    for U in subsets(range(12), 12):
        row = {d: d - len({x % d for x in U}) for d in V[:-1]}
        row[24] = 24
        yield (-1) ** len(U), row


def main():
    counts = check_pool(range(2, 13), 5, 32)
    assert len(counts) == 1024 and sum(len(S) == 5 for S in counts) == 462
    hits = {S: z for S, z in counts.items() if z[0]}
    assert hits == {V[:-1]: (24, 24, 24)}
    print(f"[0,32)  462 five-sets in 2..12 and all smaller sets  covers={hits}")

    counts = check_pool(V, 6, 24)
    rows = list(folded_rows())
    assert len(counts) == 64 and len(rows) == 4096
    for S, triple in counts.items():
        for s, expected in enumerate(triple):
            signed = sum(sign * prod(row[d] + s for d in S) for sign, row in rows)
            assert signed == expected, (S, s, signed, expected)
    print("[0,24)  64 subsets  192 signed sums agree with direct counts")
    for S, expected in [(V[:4], (0, 0, 0)), (V[:5], (24, 24, 24)), (V, (576, 600, 624))]:
        assert counts[S] == expected
        print(f"S={S}  (Z0,Z1,Z2)={counts[S]}")


if __name__ == "__main__":
    main()
