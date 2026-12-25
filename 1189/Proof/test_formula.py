"""Tiny independent checks for formula.py. No instances of the minimum are evaluated."""
import itertools
import unittest
import formula as f


def pack(w, entries):
    return sum(x << (w*j) for j, x in enumerate(entries))


def edges(w, word, n):
    return [bool(word >> (w*(j + 1) - 1) & 1) for j in range(n)]


class PrimitiveTests(unittest.TestCase):
    def test_coordinates(self):
        for n, w, s, b, base in [(7, 5, 1, 3, 2), (13, 8, 2, 4, 3),
                                 (7, 6, 5, 2, 1), (5, 2, 1, 1, 4)]:
            cols = [i//s % b for i in range(n)]
            self.assertEqual(f.ladder(n, w, s, b), pack(w, cols))
            powers = [base**(b - 1 - c) for c in cols]
            self.assertEqual(f.ladderPow(n, w, s, b, base), pack(w, powers))

    def test_arithmetic(self):
        x, y = [1, 4, 2, 3, 6, 1], [3, 0, 4, 3, 5, 1]
        n, w = len(x), 5
        X, Y = pack(w, x), pack(w, y)
        want = pack(w, [a*b for a, b in zip(x, y)])
        self.assertEqual(f.pmul(n, w, X, Y), want)
        self.assertEqual(f.pmul_cut(n, w, X + (1 << (n*w)), Y), want)
        same = edges(w, f.equalLane(n, w, X, Y), n)
        self.assertEqual(same, [a == b for a, b in zip(x, y)])
        self.assertEqual(f.cropLane(n, w, 1, 2, X), pack(w, [a//2 % 4 for a in x]))

    def test_variable_digit(self):
        n, w, p, r = 7, 14, 2, 3
        digits = [13, 26, 51, 0, 63, 23, 17]
        P = f.ladderPow(n, w, 1, r, 2**p)
        self.assertEqual(f.extract(n, w, p, r, pack(w, digits), P),
                         pack(w, [d // 4**(i % r) % 4 for i, d in enumerate(digits)]))

    def test_quantifiers(self):
        for word in range(256):
            cols = edges(2, word, 4)
            self.assertEqual(edges(4, f.collapse(2, 2, 2, word), 2),
                             [any(cols[:2]), any(cols[2:])])
            self.assertEqual(edges(4, f.every(2, 2, 2, word), 2),
                             [all(cols[:2]), all(cols[2:])])

    def test_readout(self):
        B, S = 11, 5
        for m in range(B):
            bits = [31 if m + j < B else 15 for j in range(B)]
            junk = 1 << (S*(B + 1) - 1)
            self.assertEqual(f.readout(B, S, pack(S, bits) | junk), m)

    def test_small_addresses(self):
        # k=1 is outside the theorem. Check masks against their logical predicates.
        p, k = 2, 1
        w, B = f.width(p, k), 2**p
        n = f.total(B, k)
        legal, hit = [], []
        for z, d, h, a, x, q in itertools.product(range(B), range(B), range(2),
                                                  range(B), range(2), range(2)):
            legal.append(1 < d and d + z < B and (h == 0 or d != 0))
            hit.append(h != 0 and d*q + a == x)
        self.assertEqual(edges(w, f.law(p, k), n), legal)
        self.assertEqual(edges(w, f.hit(p, k), n), hit)

    def test_synthetic_flags(self):
        # A synthetic truth table has a single winning z, with D=1 and h=k.
        B, k, w = 2, 1, 2
        legal, hit = [], []
        for z, d, h, a, x, q in itertools.product(range(2), repeat=6):
            legal.append(2 * int(z == 0 and d == 1))
            hit.append(2 * int(h == k and a == 0 and x == q))
        flags = f.flags(B, k, w, pack(w, legal), pack(w, hit))
        S = f.strideZ(B, k, w)
        self.assertEqual(edges(S, flags, B), [True, False])
        self.assertEqual(f.readout(B, S, flags), 1)


if __name__ == "__main__":
    unittest.main()
