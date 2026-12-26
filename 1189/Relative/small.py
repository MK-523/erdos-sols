"""Independent small check of the index conventions and acceptance rule.
Run with Python 3.10+. Uses only the standard library. k=5 is below the
range of the asymptotic estimates. No simulation of the large T is needed.
"""
from functools import cache, reduce
from itertools import combinations, permutations, product
from operator import or_
from math import lcm, prod

k = 5
axes = [(p, a) for p in (2, 3, 5) for a in range(k + 2)]
top = 3 * 2**(k - 3)
limits = range(1, k + 1)


def covering(ds):
    """Search for a covering assignment starting with the least hole."""
    def go(rest, holes):
        if not holes:
            return True
        if not rest:
            return False
        x = holes[0]
        return any(go(rest - {d}, [y for y in holes if (y - x) % d]) for d in rest)
    return go(set(ds), list(range(lcm(*ds))))


def accepts(ds):
    if len(set(ds)) < k or lcm(*ds) > 2**(k - 1):
        return False
    return covering(ds) and all(not covering(set(ds) - {d}) for d in ds)


def label(d):
    mask = 0
    for j, (p, a) in enumerate(axes):
        if d % p**(a + 1) == 0:
            mask |= 1 << j
    return mask


labels = {d: label(d) for d in range(2, top + 1)
          if prod(p for p, a in axes if d % p**(a+1) == 0) == d}
relevant = 0
for mask in labels.values():
    relevant |= mask


@cache
def rows(end, prefixes):
    return tuple(tuple(d for d, mask in labels.items()
                       if not mask & ~end and (mask & ~prefix).bit_count() <= 2)
                 for prefix in prefixes)

def unrank(block, offset):
    ds = []
    for row in block:
        offset, digit = divmod(offset, len(row))
        ds.append(row[digit])
    assert offset == 0
    return tuple(ds)


def rank(block, ds):
    offset = 0
    for row, d in reversed(list(zip(block, ds))):
        offset = offset * len(row) + row.index(d)
    return offset


@cache
def block_info(end, prefixes):
    block = rows(end, prefixes)
    size = prod(map(len, block))
    if len(block[-1]) < k:
        return size, ()
    records = []
    for ds in combinations(block[-1], k):
        for ds_ordered in permutations(ds):
            if all(x in row for x, row in zip(ds_ordered, block)):
                offset = rank(block, ds_ordered)
                assert offset < size and unrank(block, offset) == ds_ordered
                records.append((offset, ds))
    return size, tuple(sorted(records))


def small_check():
    # The first visit to each row table is its lowest block offset.
    seen_tables = set()
    canonical = {}
    volume = 0

    def visit(depth, used, cost, prefixes):
        nonlocal volume
        end = used & relevant
        size, records = block_info(end, prefixes)
        if records and (end, prefixes) not in seen_tables:
            for offset, ds in records:
                canonical.setdefault(ds, volume + offset)
            seen_tables.add((end, prefixes))
        volume += size
        if depth == k:
            return
        for j, (p, _) in enumerate(axes):
            bit = 1 << j
            new = used | bit
            new_cost = cost + (p - 2 if new != used else 0)
            updated = prefixes
            if new != used and bit & relevant and new_cost <= k:
                updated = tuple(b | bit if new_cost <= i else b
                                for i, b in zip(limits, prefixes))
            visit(depth + 1, new, new_cost, updated)

    visit(0, 0, 0, (0,) * k)
    hits = {ds: j for ds, j in canonical.items() if accepts(ds)}
    assert len(set(canonical.values())) == len(canonical)
    assert all(0 <= j < volume for j in canonical.values())
    return volume, hits


@cache
def independent_cover(ds):
    """Enumerate residue assignments via bit masks, no period bound or branching."""
    length = lcm(*ds)
    all_points = (1 << length) - 1
    # A global translation fixes the residue of the largest modulus at zero.
    base = all_points // ((1 << ds[-1]) - 1)
    rows = []
    for d in ds[:-1]:
        mask = all_points // ((1 << d) - 1)
        rows.append(tuple(mask << r for r in range(d)))
    return any(reduce(or_, tup, base) == all_points for tup in product(*rows))


if __name__ == "__main__":
    volume, hits = small_check()
    direct = {ds for ds in combinations(range(2, top + 1), k)
              if independent_cover(ds)
              and all(not independent_cover(sub) for sub in combinations(ds, k - 1))}
    assert set(hits) == direct
    assert hits == {(2, 3, 4, 6, 12): 1201}
    assert volume == 314748875
    print("M(5) =", volume)
    print("First ranks =", hits)
    print("I(5) =", len(direct))
    print("Direct search over all 462 sets agrees.")
