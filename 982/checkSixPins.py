"""Exact check of the six-pin obstruction for Erdos 982. Python 3, standard library."""
from itertools import combinations, product


def forbidden(w):
    # Lower ranks mean greater distances. Start with the first entry.
    return any(w[0] >= a >= b >= c >= d for a, b, c, d in combinations(w[1:], 4))


def windows():
    for left, right in product(range(3), repeat=2):
        for middle in product(range(7), repeat=5):
            w = (left,) + middle + (right,)
            if len(set(w)) != max(w) + 1:
                continue
            if not forbidden(w) and not forbidden(w[::-1]):
                yield w


def extension_counts():
    words = list(windows())
    starts = (1 << len(words)) - 1
    yield len(words)

    # Bit j represents words[j]. For each pair of positions in the overlap,
    # mark the next words that fail the required strict increase.
    pairs = list(combinations(range(6), 2))
    fails = {(i, j): sum(1 << k for k, b in enumerate(words) if b[i] <= b[j])
             for i, j in pairs}

    # The first word uses positions 1..6 in the overlap. The next uses 0..5.
    successors = []
    for a in words:
        choices = starts
        for i, j in pairs:
            if a[i + 1] >= a[j + 1]:
                choices &= ~fails[i, j]
        successors.append(choices)

    for _ in range(5):
        starts = sum(1 << i for i, choices in enumerate(successors) if starts & choices)
        yield bin(starts).count("1")


if __name__ == "__main__":
    result = list(extension_counts())
    print(result)
    if result != [13548, 7424, 3982, 2295, 992, 0]:
        raise RuntimeError("Unexpected extension counts")
