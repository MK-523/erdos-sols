"""Exact arithmetic checks for the proposed 831/2000 improvement.

Python 3.9+ standard library. Run without -O.
"""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

N = 10**6
C = 415500
X = 417037
M = N - 2 * X
A = C * C - 2 * C * N + N * N // 2
B = 2 * N - 3 * C


def forbidden(u, w):
    return (2 * u - w) ** 2 > (4 * C - 2 * X) * (u - M) + 3 * (u - M) ** 2


def long():
    """Cover the real (w,ell) domain by closed rectangles in millionths."""
    assert forbidden(211000, 211000)
    assert 4 * M < 4 * C - 2 * X
    assert B > 3 * (X - 211000) and 2 * C > X
    stack = [(211000, 242410, 0, X - 211000)]
    leaves = [0, 0, 0, 0]
    while stack:
        w, W, l, t = stack.pop()
        if w + l >= X:
            leaves[0] += 1
            continue
        if forbidden(W, W):
            leaves[1] += 1
            continue
        # Positive R at a lower u endpoint. At the right w endpoint,
        # R decreases on [m,W]. The feasible u is above this lower bound.
        u, high = M, W
        while high - u > 1:
            mid = (u + high) // 2
            if forbidden(mid, W):
                u = mid
            else:
                high = mid
        assert forbidden(u, W)
        # L increases in w. Minimize its unpenalized quadratic over ell
        # using twice the coordinate of the clipped minimum.
        y = min(2 * t, max(2 * l, 3 * w - C))
        L = (
            16 * (A + B * w)
            + 8 * (C - 3 * w) * y
            + 4 * y * y
            - 5 * max(0, 3 * t - 2 * w) ** 2
        )
        if L > 0:
            leaves[2] += 1
            continue
        # V is scaled by 4*N^2, L by 16*N^2.
        e = W - u
        V = (
            4 * A
            + 4 * B * u
            + 4 * (C - 3 * u) * e
            - e * e
            + (4 * C - 2 * W) * l
            - l * l
        )
        # With z<=e use the intersection of the two parabolic bounds.
        small = 56**2 * V > 4 * 33**2 * e**2
        # With z>=e use z<=t and z^2<=-4*L in unscaled coordinates.
        T = 7 * V - 5 * e * e
        large = t < e or T > 28 * (t - e) ** 2 or T * t * t + 7 * L * (t - e) ** 2 > 0
        if small and large:
            leaves[3] += 1
            continue
        if W - w > 1 and (t - l <= 1 or 4 * (W - w) >= t - l):
            mid = (w + W) // 2
            stack.extend([(w, mid, l, t), (mid, W, l, t)])
        else:
            assert t - l > 1, (w, W, l, t, u, V, L)
            mid = (l + t) // 2
            stack.extend([(w, W, l, mid), (w, W, mid, t)])
    print("long", sum(leaves), "closed rectangles", leaves)


c = F(C, N)
x = F(X, N)
g = F(1, 2) - c
lo = F(2305, 10000)
hi = F(24241, 100000)


def pol(t):
    return (1 - c - t / 2) ** 2 + 4 * g * g - (1 - t) ** 2 / 2


def tan(t, a):
    return 2 * a * t - a * a


def check_inputs():
    assert pol(x) > 0
    assert F(1) - 5 * (F(3, 2) - lo / (x - lo)) ** 2 > F(".65")
    assert (
        F(B, N)
        - c
        + 6 * F(M, N)
        - F(7, 2) * (F(".2425") - F(M, N))
        - 3 * (c - x / 2)
        - 2 * (x - F(".211"))
        > 0
    )
    assert c - F(9, 2) * F(M, N) + F(3, 2) * (x - F(".211")) < 0
    assert 1 - x > c - x / 2 + (hi - F(M, N)) + F(1, 140)
    assert c - x / 2 > (hi - F(M, N)) / 2
    assert F(B, N) + 4 * F("0.211") - F("0.5") - 5 * (x - F("0.211")) > 0
    assert F(A, N * N) + F(B, N) * hi - (3 * hi - c) ** 2 / 4 > 0
    assert 2 - 4 * c + 8 * hi - 5 * x > 0
    assert pol(1 - x - hi) > -F(3, 4) * F(".16") ** 2
    assert pol(1 - x - hi) > -F(5, 4) * F(".12") ** 2
    assert 1 - x - hi - 3 * F(".41") / 4 - F(".12") / 4 > 0
    assert pol(F(".41")) > -F(5, 4) * F(".05") ** 2
    assert 1 - x - hi - 3 * x / 4 - F(".05") / 4 > 0
    assert 4 * c - 2 * x > 4 * (2 * F(M, N) - F(".211")) + 2 * (hi - F(M, N))
    assert 1 - x > c - x / 2 + (x - F(M, N)) / 2 + F(1, 140)
    assert (1 - x) / 2 > (x + F(".12")) / 8 + F(".05") + F(".022") / 2 + F(".02") + F(
        ".048"
    ) / 2


def simple():
    # Initial lower bound u > .2305.
    a = F(".035")
    for mode in [0, 1]:

        def G(H, b):
            R = 1 - x - lo - 3 * H / 4 - b / 4
            S = 1 - x - lo + g - H - b / 2
            return pol(H) + 5 * b * b / 4 + R**2 + 2 * tan(S if mode else R, a)

        h = (G(F(1), F(0)) - G(F(-1), F(0))) / 2
        t = (G(F(0), F(1)) - G(F(0), F(-1))) / 2
        minimum = G(F(0), F(0)) - 4 * h * h / 5 - F(5, 24) * (t - 3 * h / 5) ** 2
        assert minimum > 0
        print("initial", mode, minimum)
    # Both ends short.
    p = F(".04")
    q = F(".012")
    for H in [F(".36"), x]:
        R = 1 - hi - 7 * H / 4
        S = 1 - hi + g - 2 * H
        for i, T in enumerate([R, S], 1):
            bound = pol(H) + tan(R, p) + 2 * tan(T, q) - (p / 2 + i * q) ** 2 / 3
            assert bound > 0
            print("both", H, i, bound)


def reverse():
    for mode in range(32):
        table = [
            [25904, 64307, 378, 217, 155, 170, 408, 602, 503, 344],
            [22268, 58764, 304, 188, 113, 366, 525, 525, 394, 234],
            [33364, 91629, 402, 175, 135, 441, 508, 507, 448, 447],
            [27663, 64855, 409, 139, 143, 471, 504, 507, 466, 339],
            [27618, 71412, 379, 143, 120, 461, 513, 514, 463, 323],
        ]
        coeff = table[
            (
                0
                if mode & 1
                else (
                    1
                    if mode & 16
                    else 2 if not (mode & 2) else 3 if not (mode & 8) else 4
                )
            )
        ]
        lam, mu, p, q, t, s, k, l, d, e = [F(r, 10000) for r in coeff]
        assert 0 < lam < 4 and mu > 0
        assert 0 <= min(p, q, t, s, k, l, d, e)
        assert (x + F(".12")) / 8 + p + q / 2 + t + s / 2 < (1 - x) / 2

        def value(u, H, P, a, b, r):
            j = P - u
            j1 = (j + r) / 2
            j2 = (j - r) / 2
            v1 = (u + a - r) / 2
            v2 = (u - a + r) / 2
            z = u + H + x - 1
            R1 = (H - b) / 4 - z
            R2 = g - b / 2 - z
            Q1 = (H + b) / 4 - j1
            Q2 = g + b / 2 - j1
            I1 = (v2 - j2) / 2
            I2 = 1 - H - c - v1 - j2
            V1 = (v1 + u - hi) / 2
            V2 = g + a / 2 + u - hi
            D1 = (P - a) / 4 - j2
            D2 = g - a / 2 - j2
            block = (
                F(A, N * N) + F(B, N) * u + (c - 3 * u) * j + j * j + 13 * r * r / 80
            )
            atX = (
                pol(P)
                + 3 * a * a / 4
                + tan(V1, k)
                + 2 * tan(V2 if mode & 1 else V1, l)
                + tan(D1, d)
                + 2 * tan(D2 if mode & 2 else D1, e)
            )
            atY = (
                pol(H)
                + 5 * b * b / 4
                + R1 * R1
                + 2 * tan(R2 if mode & 4 else R1, p)
                + tan(Q1, q)
                + 2 * tan(Q2 if mode & 8 else Q1, t)
                + tan(I2 if mode & 16 else I1, s) / 2
            )
            return block + lam * atX + mu * atY

        def minimum(u):
            def at(i, v):
                return value(u, *(F(v if j == i else 0) for j in range(5)))

            h, w, aa, bb, rr = [(at(i, 1) - at(i, -1)) / 2 for i in range(5)]
            return (
                at(0, 0)
                - (F(4, 5) * h * h + F(5, 24) * (bb - 3 * h / 5) ** 2) / mu
                - w * w / (4 - lam)
                - aa * aa / (3 * lam)
                - F(20, 13) * rr * rr
            )

        end1 = minimum(lo)
        end2 = minimum(hi)
        assert 2 * minimum((lo + hi) / 2) >= end1 + end2
        assert min(end1, end2) > F(".0002")
    print("reverse 32 pairs of minima all > 1/5000")


if __name__ == "__main__":
    check_inputs()
    simple()
    reverse()
    long()
