"""Finite part of Nine.md. Python 3.9+ standard library."""
from functools import lru_cache
from itertools import product

import checkWindows


def large_patterns():
    for end in product("1234", repeat=4):
        if end.count("1") < 3:
            continue
        for mid in product("234", repeat=5):
            a = "".join(end[:2] + mid + end[2:])
            if (set(a) == set("1234") and a.count("4") <= 2
                    and a.count("3") + a.count("4") <= 4):
                yield a


def first(a):
    return a.index(max(a))


def last(a):
    return a.rindex(max(a))


def allowed(a, b, d):
    # a starts at 0, b at d. Only x in b, y in a with x < y matter.
    for i, ch in enumerate(b):
        if ch == "0":
            continue
        x = d + i
        for y in range(max(0, x+1), len(a)):
            if (a[y] != "0" and (x < 0 or a[y] >= a[x])
                    and (y-d >= len(b) or ch >= b[y-d])):
                return False
    return True


def extend(a, levels):
    def generate(b):
        j = len(b)
        if j == 9:
            yield b
            return
        lo = max((b[i]+1 for i in range(j) if a[i] <= a[j]), default=0)
        for k in range(lo, levels):
            yield from generate(b + (k,))
    return generate(())


@lru_cache(None)
def reach(a, r):
    if r == 0:
        return {tuple(map(int, a))}
    return {b for x in reach(a, r-1) for b in extend(x, 4+r)}


@lru_cache(None)
def viable_extension(a, r):
    if r == 4:
        return True
    return any(viable_extension(b, r+1) for b in extend(a, r+5))


def feasible(s):
    return viable_extension(tuple(map(int, s)), 0)


def agrees(a, b, r):
    if r > 4:
        return True
    goal = tuple(range(r)) + tuple(int(x)+r-1 for x in b[:9-r])
    return goal in reach(a, r)


def lower_bound(a, ordered):
    best = None
    for d in range(-8, 10):
        for cost, b in ordered:
            h = 18*(d-4) + cost
            if best is not None and h >= best:
                break
            if d + first(b) >= last(a) and allowed(a, b, d):
                best = h
                break
    assert best is not None
    return best


def core(edges):
    # Every directed cycle survives deletion of sources and sinks.
    while True:
        common = {a for a, b, r in edges} & {b for a, b, r in edges}
        new = {(a, b, r) for a, b, r in edges if a in common and b in common}
        if new == edges:
            return new
        edges = new


def bridge(a, b, r, lower, F):
    paths = [()]
    sizes, counts = [], []
    for j in range(1, r):
        low = lower[a] + 2*(j-1)
        high = -lower[b[::-1]] - 2*(r-1-j)
        pool = []
        for s in F:
            offset = 18*(first(s)-4-j)-F[s]
            for d in range(-((offset-low)//18), (high-offset)//18+1):
                if allowed(a, s, d) and allowed(s, b, r-d):
                    pool.append((s,d))
        paths = [p+((s,d),) for p in paths for s,d in pool
                 if all(allowed(t, s, d-e) for t,e in p)]
        sizes.append(len(pool))
        counts.append(len(paths))
    print("gap", r, "choices", sizes, "path counts", counts)
    return bool(paths)


def check():
    P = checkWindows.check()
    F = {s: P[s]-P[s[::-1]]-9*(last(s)-first(s))
         for s in P if len(s) < 8 or "1" not in s[3:5]}
    ordered = sorted((18*(first(s)-1)-F[s], s) for s in F)
    large = list(large_patterns())
    print("small", len(F), "large", len(large))
    viable = {a for a in large if feasible(a) and feasible(a[::-1])}
    print("extendible in both directions", len(viable))
    viable.remove("113242311")
    assert len(viable) == 55
    assert viable == {a[::-1] for a in viable}
    lower = {a: lower_bound(a, ordered) for a in viable}
    print("minimum lower bound", min(lower.values()))
    assert min(lower.values()) >= -5
    edges = {(a,b,r) for a in viable for b in viable for r in range(1, 8)
             if (r == 1 or 2*(r-2) <= -lower[a]-lower[b[::-1]]) and allowed(a,b,r)}
    print("edges", len(edges), "in core", len(core(edges)))
    reduced = {(a,b,r) for a,b,r in core(edges)
               if agrees(a,b,r) and agrees(b[::-1],a[::-1],r)}
    loops = core(reduced)
    print("after overlaps", len(reduced), "remaining core", sorted(loops))
    for a, b, r in sorted(loops):
        assert not bridge(a, b, r, lower, F)
    edges -= (core(edges) - reduced) | loops
    assert not core(edges)
    prev = viable
    steps = 0
    while prev:
        prev = {b for a,b,r in edges if a in prev}
        steps += 1
    assert steps <= 5
    print("maximum deep large rows per run at most", steps)


if __name__ == "__main__":
    check()
