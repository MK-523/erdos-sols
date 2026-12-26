"""Independent finite checks for Erdos 1189. Run with Python 3.10+.

The search uses exact period bitsets and no external data or libraries.
It proves minima up to the last size tested, not an asymptotic bound.
"""
from functools import cache
from itertools import combinations
from math import isqrt, lcm


@cache
def powers(limit):
    """Pairs (p, p**j) for prime p and j >= 1."""
    result = []
    for p in range(2, limit + 1):
        if all(p % q for q in range(2, isqrt(p) + 1)):
            t = p
            while t <= limit:
                result.append((p, t))
                t *= p
    return result


@cache
def peel(ds):
    """Remove rows that cannot occur in an irreducible subset.

    If fewer than p rows have p**j | d, any cover still covers after
    removing them. Otherwise translate a point missed by the other rows
    by multiples of their lcm. Each removed row can meet at most one
    residue of the translation index modulo p. This cannot suffice.
    Both directions of coverability therefore survive each removal.
    """
    for p, t in powers(max(ds, default=1)):
        if 0 < sum(d % t == 0 for d in ds) < p:
            return peel(tuple(d for d in ds if d % t))
    return ds


@cache
def options(period, d):
    # A residue class is one bit per point of the common period.
    zero = ((1 << period) - 1) // ((1 << d) - 1)
    return [(a, zero << a, [(t, a // (t // p) % p)
                            for p, t in powers(d) if d % t == 0])
            for a in range(d)]


def witness(ds):
    """Find covering residues from scratch, or return None."""
    period = lcm(*ds)
    if sum(period // d for d in ds) < period:
        return None

    # By CRT each prime-power digit can be permuted independently on the
    # entire period. A congruence still fixes a prefix of digits at each
    # prime. Rename digit values in order of first use as 0,1,2,... .
    # First occurrences must be zero. Later choices obey the same rule.
    rows, used = [], {}
    for d in ds:
        row = [(a, bits, digits) for a, bits, digits in options(period, d)
               if all(t in used or v == 0 for t, v in digits)]
        rows.append(row)
        used.update((t, 0) for t, _ in row[0][2])

    def search(i, missing):
        if not missing:
            return (0,) * (len(ds) - i)
        # Even independent best choices for the remaining rows must
        # together hit at least this many points, ignoring any overlaps.
        capacity = sum(max((bits & missing).bit_count() for _, bits, _ in row)
                       for row in rows[i:])
        if capacity < missing.bit_count():
            return None
        for a, bits, digits in rows[i]:
            # A row hitting no missing point can be retargeted to a
            # missing point, then unused digit values renamed afresh.
            if not (bits & missing) or any(v > used[t] for t, v in digits):
                continue
            new = [t for t, v in digits if v == used[t]]
            for t in new:
                used[t] += 1
            tail = search(i + 1, missing & ~bits)
            if tail is not None:
                return (a,) + tail
            for t in new:
                used[t] -= 1
        return None

    return search(0, (1 << period) - 1)


@cache
def covers(ds):
    return witness(peel(ds)) is not None


def check_assignment(ds, residues):
    """Double-check positive certificates directly without bitsets."""
    assert len(ds) == len(residues) == len(set(ds))
    assert all(0 <= a < d for d, a in zip(ds, residues))
    for x in range(lcm(*ds)):
        assert any(x % d == a for d, a in zip(ds, residues))


def minimum(pool, k):
    # Every irreducible set below the height cap survives the initial
    # peeling. Visit all candidate k-sets in order of increasing maximum.
    tried = 0
    for i in range(k - 1, len(pool)):
        for smaller in combinations(pool[:i], k - 1):
            tried += 1
            ds = smaller + (pool[i],)
            if peel(ds) != ds:
                continue
            # Any proper covering subset extends to a one-row deletion.
            # Each deletion gets its own existential choice of residues.
            if any(covers(ds[:j] + ds[j + 1:]) for j in reversed(range(k))):
                continue
            residues = witness(ds)
            if residues is not None:
                check_assignment(ds, residues)
                return ds, residues, tried
    raise AssertionError(f"No witness for size {k} below this cap")


def private_points():
    ds = (2, 3, 5, 6, 8, 10, 15, 20, 24, 40, 60, 120)
    residues = (0, 0, 0, 1, 1, 1, 2, 3, 11, 13, 29, 119)
    points = (4, 27, 5, 7, 113, 71, 47, 23, 59, 53, 29, 119)
    check_assignment(ds, residues)
    for owner, x in zip(ds, points):
        assert [d for d, a in zip(ds, residues) if x % d == a] == [owner]

    kept = tuple(d for d in ds if d not in (40, 120))
    changed = dict(zip(ds, residues))
    changed.update({24: 5, 60: 59})
    check_assignment(kept, tuple(changed[d] for d in kept))
    # Also solve the reduced problem without supplying any residues.
    fresh = witness(kept)
    assert fresh is not None
    check_assignment(kept, fresh)
    print("\nPeriod 120. Original cover and all 12 private points verified.")
    print("Deleting 40 and 120 and changing 24 to 5 and 60 to 59 gives a cover.")
    print("Independent search on", kept, "found residues", fresh)
    print("The fixed assignment is minimal. The modulus set is reducible.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the certificate checks are enabled.")
    pool = peel(tuple(range(2, 49)))
    print("Height cap 48. Surviving pool", pool)
    print("k   m(k)  tried   moduli and corresponding covering residues")
    minima = []
    for k in range(5, 17):
        ds, residues, tried = minimum(pool, k)
        minima.append(ds[-1])
        print(f"{k:2d}   {ds[-1]:2d}   {tried:5d}   {ds}  {residues}")
    # The reference values are used only after the entire search.
    assert minima == [12, 24, 36, 36, 30, 30, 36, 36, 36, 36, 45, 48]
    private_points()
