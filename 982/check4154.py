"""Exact arithmetic checks for the proposed 2077/5000 improvement.

Standard library only. Run with python3 -B check4154.py.
These tests certify the terminal inequalities assuming the geometric reduction.
They do not check the reduction itself.
"""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled, without -O.")

N = 10**6
C = 415400
X = 416347
M = N - 2 * X
A = C * C - 2 * C * N + N * N // 2
B = 2 * N - 3 * C


def forbidden(u, w):
    return (2 * u - w) ** 2 > (4 * C - 2 * X) * (u - M) + 3 * (u - M) ** 2


def long(step=100):
    assert forbidden(211000, 211000)
    boxes = 0
    margin = N**2
    # w,l in units of 1/N. Bounds V,L represent four times the
    # indicated expressions, in units of 1/N^2.
    for w in range(211000, 242000, step):
        W = w + step
        u = M
        high = W
        if forbidden(high, W):
            continue
        while high - u > 1:
            mid = (u + high) // 2
            if forbidden(mid, W):
                u = mid
            else:
                high = mid
        assert forbidden(u, W)
        V0 = 4 * A + 4 * B * u + 4 * (C - 3 * u) * (W - u) - (W - u) ** 2
        for l in range(0, X - w + 1, step):
            t = l + step
            V = V0 + (4 * C - 2 * W) * l - t * t
            L = 4 * (A + B * w + (C - 3 * W) * t + l * l)
            # 4L+V in scaled units after accounting for a truncated cut
            a = max(V - 4 * t * t, 4 * L + max(V, 0) - 5 * max(3 * t - 2 * w, 0) ** 2)
            assert a > 0, (w, l, u, V, L)
            boxes += 1
            margin = min(margin, a)
    assert boxes > 0
    print("long", boxes, "boxes, minimum positive integer", margin)


c = F(C, N)
x = F(X, N)
g = F(1, 2) - c
lo = F(2314, 10000)
hi = F(242, 1000)


def pol(t):
    return (1 - c - t / 2) ** 2 + 4 * g * g - (1 - t) ** 2 / 2


def tan(t, a):
    return 2 * a * t - a * a


def check_inputs():
    assert pol(x) > 0
    assert F(B, N) + 4 * F("0.211") - F("0.5") - 5 * (x - F("0.211")) > 0
    assert F(A, N * N) + F(B, N) * hi - (3 * hi - c) ** 2 / 4 > 0
    assert 2 - 4 * c + 8 * hi - 5 * x > 0
    assert pol(1 - x - hi) > -F(3, 4) * F(".15") ** 2
    assert pol(1 - x - hi) > -F(5, 4) * F(".117") ** 2
    assert 1 - x - hi - 3 * x / 4 - F(".117") / 4 > 0
    assert 4 * c - 2 * x > 4 * (2 * F(M, N) - F(".211"))
    assert x < 9 * lo / 5
    assert 2 * F(M, N) > hi
    assert F(B, N) + 4 * F(M, N) - F(1, 2) > 5 * hi / 2
    assert x > c and 0 < hi - F(M, N) < F(".075") < c - x / 2
    assert c - x / 2 + F(".075") + F(1, 140) < 1 - x
    assert F(B, N) - c - 5 * hi / 2 + 5 * F(M, N) > 0
    assert 1 - hi < 2 * x and (1 - hi) / 2 > F(".36")
    assert 2 * c > x and 2 * x > F(1, 2)
    assert (1 - x) / 2 > (x + F(".117")) / 8 + F(".04") + F(".017") / 2 + F(".017") + F(
        ".046"
    ) / 2


def simple():
    # Initial lower bound u > .2314.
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
    # Bits 0 through 4 select the second member in each minimum
    # in the order V, D, R, Q, I. Each case uses its own supporting lines.
    for mode in range(32):
        if mode & 16:
            coeff = [2142, 5328, 29, 15, 15, 35, 50, 49, 40, 26]
        elif mode & 1:
            coeff = [2269, 5020, 32, 17, 17, 39, 49, 48, 40, 26]
        else:
            coeff = [2137, 5366, 37, 13, 14, 44, 48, 49, 46, 33]
        lam, mu, p, q, t, s, k, l, d, e = [F(r, 1000) for r in coeff]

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
                F(A, N * N) + F(B, N) * u + (c - 3 * u) * j + j * j + 11 * r * r / 64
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

        assert 0 < lam < 4 and mu > 0
        assert (x + F(".117")) / 8 + p + q / 2 + t + s / 2 < (1 - x) / 2

        def minimum(u):
            def at(i, v):
                return value(u, *(F(v if j == i else 0) for j in range(5)))

            # Linear coefficients from centered differences.
            h, w, aa, bb, rr = [(at(i, 1) - at(i, -1)) / 2 for i in range(5)]
            return (
                at(0, 0)
                - (F(4, 5) * h * h + F(5, 24) * (bb - 3 * h / 5) ** 2) / mu
                - w * w / (4 - lam)
                - aa * aa / (3 * lam)
                - F(16, 11) * rr * rr
            )

        end1 = minimum(lo)
        end2 = minimum(hi)
        assert 2 * minimum((lo + hi) / 2) >= end1 + end2
        assert min(end1, end2) > F(".0003")
    print("reverse 32 pairs of minima all > 3/10000")


if __name__ == "__main__":
    check_inputs()
    simple()
    reverse()
    long()
