"""Potential certificates for WeightedPins.md. Python 3, standard library."""
from collections import defaultdict
from itertools import combinations, product

PAIRS = list(combinations(range(8), 2))


def forward_possible(w):
    """Necessary tests if the forward list increases through m-3."""
    return w[0] <= 2 and not any(
        w[0] >= a >= b >= c >= d for a, b, c, d in combinations(w[1:], 4)
    )


def longer_possible(w):
    """Additional necessary tests if the list increases through m-2."""
    return w[0] > w[1] and w[1] <= 1 and not any(
        w[1] >= a >= b >= c for a, b, c in combinations(w[2:], 3)
    )


def states():
    for w in product(range(7), repeat=7):
        if len(set(w)) != max(w) + 1:
            continue
        rev = w[::-1]
        incoming = outgoing = extra_left = extra_right = 0
        for bit, (j, k) in enumerate(PAIRS):
            if k < 7:
                if w[j] >= w[k]:
                    outgoing |= 1 << bit
            elif w[j] >= 3:
                extra_right |= 1 << bit
            if j > 0:
                if w[j - 1] <= w[k - 1]:
                    incoming |= 1 << bit
            elif w[k - 1] >= 3:
                extra_left |= 1 << bit
        for f in range(1 + forward_possible(w)):
            for b in range(1 + forward_possible(rev)):
                inc = incoming | (f * extra_left)
                out = outgoing | (b * extra_right)
                c2 = 2 - f * longer_possible(w) - b * longer_possible(rev)
                c3 = 2 - f - b
                yield inc, out, c2, c3


def allowed_predecessors(ins, outs):
    # Bit t represents outs[t]. For each incoming mask keep precisely the
    # outgoing masks that have empty intersection with that incoming mask.
    blocks = [sum(1 << t for t, o in enumerate(outs) if o & (1 << bit))
              for bit in range(len(PAIRS))]
    choices = {}
    for i in ins:
        mask = (1 << len(outs)) - 1
        for bit, block in enumerate(blocks):
            if i & (1 << bit):
                mask &= ~block
        choices[i] = mask
    return choices


def layers(potential):
    result = defaultdict(int)
    for t, h in enumerate(potential):
        result[h] |= 1 << t
    return sorted(result.items())


def verify(rows, size, choices, a, b, target):
    # Rows are (incoming mask, outgoing mask index, cost).
    weighted = [(i, t, a * c2 + b * c3 - target) for i, t, c2, c3 in rows]
    potential = [0] * size
    for _ in range(16):
        groups = layers(potential)
        best = {i: next(h for h, g in groups if g & preds)
                for i, preds in choices.items() if preds}
        updated = potential.copy()
        for i, t, cost in weighted:
            if i in best:
                updated[t] = min(updated[t], best[i] + cost)
        if updated == potential:
            break
        potential = updated

    # Check every nonempty intersection with every potential level afresh.
    groups = layers(potential)
    for i, t, cost in weighted:
        for h, group in groups:
            if potential[t] > h + cost and choices[i] & group:
                raise RuntimeError("An allowed transition violates the bound")
    return min(potential), max(potential)


def main():
    rows = sorted(set(states()))
    ins = sorted({s[0] for s in rows})
    outs = sorted({s[1] for s in rows})
    print("states, incoming masks, outgoing masks", len(rows), len(ins), len(outs))
    index = {o: t for t, o in enumerate(outs)}
    rows = [(i, index[o], c2, c3) for i, o, c2, c3 in rows]
    choices = allowed_predecessors(ins, outs)
    for data in [(5, 0, 3), (0, 4, 1), (1, 1, 1)]:
        bounds = verify(rows, len(outs), choices, *data)
        print("verified", data, "potential range", bounds)


if __name__ == "__main__":
    main()
