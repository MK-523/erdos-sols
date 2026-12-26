"""Exact finite potential for eight consecutive targets in Erdos 982.

Python 3.9+ standard library. The bit in position i represents word i.
"""
from collections import defaultdict
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

WIDTH = 8


def patterns():
    # Choose nonzero positions including the first. Start with the
    # farthest class and truncate the last class at strict overflow.
    def assign(sites, word, level):
        if level == 1:
            for i in sites:
                word[i] = "1"
            yield "".join(word).rstrip("0")
            for i in sites:
                word[i] = "0"
            return
        for size in range(1, len(sites) - 2 * (level - 1)):
            for chosen in combinations(sites, size):
                for i in chosen:
                    word[i] = str(level)
                rest = tuple(i for i in sites if i not in chosen)
                yield from assign(rest, word, level - 1)
                for i in chosen:
                    word[i] = "0"

    for h in range(1, 4):
        for more in combinations(range(1, WIDTH), 2 * h):
            yield from assign((0,) + more, ["0"] * WIDTH, h)


def centered(word):
    shift = word.index(max(word))
    return {i - shift: int(v) for i, v in enumerate(word) if v != "0"}


def incoming(words):
    # A pair x<y forbids switching if the old row selects y at
    # least as far as x and the new row selects x at least as far as y.
    limit = WIDTH - 1
    full = (1 << len(words)) - 1
    old = {
        (x, y): sum(
            1 << i
            for i, a in enumerate(words)
            if y in a and a[y] >= a.get(x, 0)
        )
        for x in range(-limit, limit)
        for y in range(x + 1, limit + 1)
    }
    for b in words:
        incoming_row = []
        for d in range(7):
            forbidden = 0
            for u, level in b.items():
                x = u + d
                for y in range(x + 1, limit + 1):
                    if level >= b.get(y - d, 0):
                        forbidden |= old[x, y]
            incoming_row.append(full ^ forbidden)
        yield incoming_row


def groups(values):
    masks = defaultdict(int)
    for i, value in enumerate(values):
        masks[value] |= 1 << i
    return sorted(masks.items())


def solve(edges):
    # A relaxation only searches for a certificate. A fresh pass verifies it.
    labels = [0] * len(edges)
    for _ in range(50):
        layers = groups(labels)
        improved = []
        for high, row in zip(labels, edges):
            for d, allowed in enumerate(row):
                cost = 9 * d - 10
                if layers[0][0] + cost >= high:
                    break
                if not allowed:
                    continue
                for v, mask in layers:
                    if v + cost >= high:
                        break
                    if allowed & mask:
                        high = v + cost
                        break
            improved.append(high)
        if labels == improved:
            return labels
        labels = improved
    raise RuntimeError("Potential search did not stabilize.")


def check():
    names = sorted(patterns())
    assert len(set(names)) == len(names) == 4760
    words = [centered(s) for s in names]
    edges = list(incoming(words))
    labels = solve(edges)
    assert min(labels) == -52 and max(labels) == 0
    layers = groups(labels)
    # At d >= 7, 9d - 10 >= 53, larger than the entire label range.
    assert 9 * 7 - 10 > max(labels) - min(labels)
    for j, row in enumerate(edges):
        for d, allowed in enumerate(row):
            for v, mask in layers:
                if labels[j] - v > 9 * d - 10:
                    assert not (allowed & mask), (names[j], d, v)
    # Any next first farthest is at least the current farthest span away.
    for a, v in zip(words, labels):
        span = max(i for i, c in a.items() if c == max(a.values()))
        assert -52 - v <= 9 * span - 10
    print(len(words), "patterns verified, labels", min(labels), "through", max(labels))
    return dict(zip(names, labels))


if __name__ == "__main__":
    check()
