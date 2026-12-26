"""Compare the base and parity-weighted band permutations on finite boxes.

Only the low bits up to the first disagreement are needed. This does not
build the large natural rank used in the Lean existence proof.
"""
import argparse
from functools import cmp_to_key


def width(x, boost):
    u = abs(x)
    if u == 0:
        return 0
    s = 1
    while 3*s <= u:
        s *= 3
    if 26*u < 34*s:
        w = 8*s
    elif 26*u < 45*s:
        w = 32*s+1
    elif 26*u < 59*s:
        w = 120*s
    else:
        w = 104*s+1
    early = (x >= 0 and x % 2 == 0) or (x < 0 and x % 2 == 1)
    return w if early or not boost else 37*w


def order(points, boost):
    widths = {x: width(x, boost) for x in points}

    def compare(x, y):
        if x == y:
            return 0
        if widths[x] != widths[y]:
            return widths[x] - widths[y]
        q = (x-y) & (y-x)
        return -1 if ((x//q) % 2 == widths[x] % 2) else 1

    return sorted(widths, key=cmp_to_key(compare))


def check(n, boost):
    ranks = {v: i for i, v in enumerate(order(range(-n, n+1), boost))}
    counts = [0, 0]
    examples = [None, None]
    total = 0
    for step in range(1, 2*n//3+1):
        for x in range(-n, n-3*step+1):
            total += 1
            y, z, w = x+step, x+2*step, x+3*step
            if ranks[x] < ranks[y] < ranks[z] < ranks[w]:
                a, b, c, d, j = x, y, z, w, 0
            elif ranks[w] < ranks[z] < ranks[y] < ranks[x]:
                a, b, c, d, j = w, z, y, x, 1
            else:
                continue
            counts[j] += 1
            examples[j] = examples[j] or (a, b, c, d)
            if not (max(abs(a), abs(b), abs(c), abs(d)) < 13*step
                    and step < 5*abs(a)
                    and step <= (445 if boost else 13)*min(abs(b), abs(c), abs(d))
                    and (not boost or step % 2 == 0)):
                raise AssertionError((a, b, c, d))
    print("weighted" if boost else "base", total, counts, examples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--radius", type=int, default=1024)
    args = parser.parse_args()
    if args.radius <= 0:
        parser.error("radius must be positive")
    for weighted in (False, True):
        check(args.radius, weighted)
