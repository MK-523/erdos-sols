"""Compute the induced order in [-N,N] without expanding enormous blocks.

Uses the early activation variant in the accompanying note. CPython 3.10+
and the standard library suffice. This is a finite check of a partial result.
"""
from functools import cache, cmp_to_key
from argparse import ArgumentParser


def require(test, message):
    if not test:
        raise AssertionError(message)


def model(N, K):
    require(N >= 1 and K >= 0, "Require N >= 1, K >= 0")
    # M is an upper bound on all old magnitudes. Stage zero lists the right ray.
    # Stages starting above 2N agree on all activation tests in the box.
    bounds = []
    M = 2
    while M <= 2*N:
        Q = max(1 << K, 1 << (2*M).bit_length())
        bounds.append((M, Q))
        M = 5*M*3**min(Q, (2*N).bit_length())
    Q = max(1 << K, 1 << (2*M).bit_length())
    bounds.extend([(M, Q), (M, Q)])

    @cache
    def preference(i, q, r):
        """Return the preferred bit at the residue r modulo q in stage i."""
        if q >= bounds[i][1]:
            # At most one old integer can lie in this node. If it exists,
            # it is the balanced representative z; otherwise favor the child
            # containing the nearest representative on the current side.
            z = r if 2*r < q else r-q
            if abs(z) <= bounds[i][0] and any(in_support(j, z) for j in range(i)):
                return (z//q) % 2
            return i % 2
        j = next(t for t in range(i+1) if q < bounds[t][1])
        if j == 0:
            return i % 2
        return preference(j-1, q, r) ^ ((i-j) % 2)

    @cache
    def in_support(i, x):
        """Coverage of this side through i; old points need not be relisted."""
        if i % 2 != int(x < 0):
            return False
        M, Q = bounds[i]
        if abs(x) <= 5*M:
            return True
        # Q-1-rank equals the binary number whose bits encode choosing
        # the first child. Stop when the radius already exceeds the query.
        exponent = 0
        q = 1
        while q < Q:
            first = preference(i, q, x % q)
            exponent = 2*exponent + ((x//q) % 2 == first)
            if exponent >= abs(x).bit_length():
                return True
            q *= 2
        return abs(x) <= 5*M*3**exponent

    def stage(x):
        return next(i for i in range(len(bounds)) if in_support(i, x))

    times = {x: stage(x) for x in range(-N, N+1)}

    def compare(x, y):
        if times[x] != times[y]:
            return times[x]-times[y]
        if x == y:
            return 0
        q = (x-y) & (y-x)
        first = preference(times[x], q, x % q)
        return -1 if (x//q) % 2 == first else 1

    order = sorted(times, key=cmp_to_key(compare))
    return order, times, bounds


def check(N, K):
    order, times, bounds = model(N, K)
    require(sorted(order) == list(range(-N, N+1)), "coverage")
    rank = {x: j for j, x in enumerate(order)}
    count, total, diffs, sample = 0, 0, set(), None
    for step in range(1, 2*N//3 + 1):
        q = step & -step
        for x in range(-N, N-3*step+1):
            total += 1
            a,b,c,d = x,x+step,x+2*step,x+3*step
            if rank[d] < rank[c] < rank[b] < rank[a]:
                a,b,c,d = d,c,b,a
            elif not rank[a] < rank[b] < rank[c] < rank[d]:
                continue
            count += 1
            diffs.add(step)
            sample = sample or (a,b,c,d)
            i = times[b]
            require(times[a] == i and times[c] == times[d] == i+1, (a,b,c,d))
            require((a<0) == (b<0) != (c<0) == (d<0), "side rule")
            require(q >= bounds[i][1] and q >= 1 << K, "activation")
            require(q != step, "power of two")
            require(bounds[i+1][1] > q, "node did not activate")
    print(f"N={N} K={K} | {total} progressions, {count} ordered, "
          f"{len(diffs)} distinct gaps, first example {sample}")
    return order


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--radius", type=int, default=512)
    p.add_argument("--depth", type=int, default=0)
    p.add_argument("--show", action="store_true", help="print induced finite order")
    args = p.parse_args()
    order = check(args.radius, args.depth)
    if args.show:
        print(*order)
