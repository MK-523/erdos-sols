"""Exact arithmetic checks for the proposed 8313n/20000 - 1/4 bound.

All orders are checked directly. No earlier checker is imported.

Python 3.9+ standard library. Run without -O.
"""

from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

N = 10**6
C = 415650
X = 418072
M = N - 2 * X
A = C * C - 2 * C * N + N * N // 2
B = 2 * N - 3 * C


def forbidden(u, w):
    return (2 * u - w) ** 2 + 4 * (X - C) * (u - M - X + C) > (4 * C - 2 * X) * (
        u - M
    ) + 3 * (u - M) ** 2


def quad_box(w, W, l, t, u, Z, V):
    """Additional certificate in units of N, using the exact two-cut gain."""
    theta = F(17, 2)
    tau = F(12, 13) * theta
    T = F(1, 2) + F(3, 4)*theta
    th = theta - 1
    rp = F(5, 4) - th**2/(16*T)
    rm = rp + (theta+5)/12
    U = 8+theta/4-1/(16*T)
    Z2 = F(1, 4)-F(9, 16)/T
    ru = -F(11, 2)-th/(8*T)
    rz = -F(5, 2) + th/(2*T)
    curvature = U - ru**2/(4*rm)
    assert rm > rp > 0 and curvature > 0
    assert 4*U*rp < ru**2 and 4*Z2*rm < rz**2

    # Upper bound for u from V <= z^2, using the tangent in u.
    den = 4*(B-C+3*u)-10*(W-u)
    assert den > 0
    top = min(W, u+(4*Z*Z-V+den-1)//den)
    if top < u:
        return True

    def corner(D, z, second, p, h):
        def bound(y, middle):
            e = D-y
            R4 = ((2*y-D)**2-(4*C-2*X)*(y-M)
                  -3*(y-M)**2+4*(X-C)*(y-M-X+C))
            v4 = 4*A+4*B*y+4*(C-3*y)*e-e*e+(4*C-2*D)*l-l*l
            g = F(X-y+M, 4) - (F(t+z, 2) if second else e+F(t-z, 2))
            bt = -F(e+D-t, 2)-2*z+(-1 if second else 1)*2*tau*p+4*h
            br = F(11, 2)*e-F(5, 2)*z-th*bt/(4*T)
            constant = ((v4+theta*R4)/4 - F(5, 2)*e*z
                        +5*e*e+F(1, 4)*(e-z)**2
                        +tau*(2*p*g-p*p)-bt**2/(4*T)
                        +F(e*(D-t+z), 2)+2*h*(N-2*C-D+z-h))
            if middle:
                return constant-br**2/(4*rm)
            return constant-min(0, br)**2/(4*rp)

        # The middle expression after eliminating s and r is a
        # quadratic in y. Check its leading coefficient independently.
        mid = bound(u, True)
        step = bound(u+1, True)
        back = bound(u-1, True)
        assert step+back-2*mid == 2*curvature
        shift = min(top-u, max(0, (back-step)/(4*curvature)))
        best = mid+shift*((step-back)/2+shift*curvature)
        return min(best, bound(u, False), bound(top, False))

    correction = (F(11, 2)+theta/4)*(W-w)**2/4
    # Choose two tangents per arm and rectangle, common to all corners.
    return all(
        any(
            all(corner(D, z, second, p, h)>correction
                for D in (W, w) for z in (Z, 0))
            for p in (0, 5000, 10000)
            for h in (0, 10000, 20000, 30000, 40000)
        )
        for second in (True, False)
    )


def long():
    """Cover the real (w,ell) domain by closed rectangles in millionths."""
    assert forbidden(211000, 211000)
    assert (2 * M - 243323) ** 2 > 4 * (X - C) ** 2
    assert 4 * M + 4 * (X - C) < 4 * C - 2 * X
    assert B > 3 * (X - 211000) and 2 * C > X
    stack = [(211000, 243323, 0, X - 211000)]
    leaves = [0, 0, 0, 0, 0]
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
        # b(w,t) is a lower bound for the finite linear coefficient.
        # If negative, use nu < (x-w-l)/1.5. Round down, preserving
        # a lower bound in the scale 16*N^2.
        coef = (B + 4 * w - N // 2 - 5 * t + N - X - C) * 1000 - 250 * (
            2 * N - 2 * C + 3 * w - t
        )
        L += 16 * min(0, coef) * (X - w - l) // 1500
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
        # Z bounds z from above. H is convex in z, with the two
        # endpoint tests below. G is the extra penalty from YX.
        Z = min(t, isqrt((-L) // 4) + 1)

        def H(z):
            # The u derivative is in units of N. The correction from
            # a negative derivative uses the curvature bound 8.
            eta = F(320, 673)
            ce = F(805, 2692)
            du = (
                B - C + 3*u + 8*(u-e-C+F(X,2)-F(3,2)*(u-M)+X-C)
                - (F(1,2)+2*ce)*e - 2*z - F(5,4)*max(0,2*e-z)
            )
            bad = max(eta*e+F(z,2), (1-eta)*e-F(z,2))
            G = F(8,3)*max(0, F(X-u+M,4)-bad-F(t,2))**2
            return (
                (z-e)**2 - ce*e**2 - F(5,16)*max(0,2*e-z)**2
                - G + F(min(0,du)**2,16)
            )

        if V > 4 * max(H(0), H(Z)):
            leaves[3] += 1
            continue
        if quad_box(w, W, l, t, u, Z, V):
            leaves[4] += 1
            continue
        if W - w > 1 and (t - l <= 1 or 4 * (W - w) >= t - l):
            mid = (w + W) // 2
            stack.extend([(w, mid, l, t), (mid, W, l, t)])
        else:
            assert t - l > 1, (w, W, l, t, u, V, L)
            mid = (l + t) // 2
            stack.extend([(w, W, l, mid), (w, W, mid, t)])
    assert sum(leaves) > 0
    print("long", sum(leaves), "closed rectangles", leaves)


c = F(C, N)
x = F(X, N)
g = F(1, 2) - c
lo = F(228, 1000)
hi = F(243323, 1000000)
RANGES = [(F(1,20), F(".043")), (F(1,56), F(".013")), (F(1,80), F(0))]


def exact_pol(t):
    return (1 - c - t / 2) ** 2 + 4 * g * g - (1 - t) ** 2 / 2


def pol(t):
    return exact_pol(t) - F(1, 10**7)


def tan(t, a):
    return 2 * a * t - a * a


def check_inputs():
    a0 = c - x / 2
    delta = eta = F(1, 4)
    top = F(".857")
    nu = F(1, 20)
    m = F(M, N)
    assert 3*c-eta <= 1
    for n in range(4,20):
        assert (2*n+4)//5 >= c*n-eta
    assert 2 * c + 2 * delta * nu <= top
    for H in [x, top]:
        assert pol(H) > 0 and pol(H) + nu * ((c - H / 2) / 2 - 3 * nu / 16) > 0
    assert 6 - 10 * (c + delta * nu) - x > F("1.30")
    for n in range(20, 1400):
        gap = F(((8313 * n - 5000 - 1) % 20000) + 1, 20000)
        extra = F(".043") if n <= 55 else F(".013") if n < 80 else F(0)
        assert F("1.30") * min(gap, F(".05")) - F(3,16*n) >= extra
    assert F(1, 10**7) > F(3, 16 * 1400**2)
    assert 1 - x > c + delta * nu
    coeff = lambda s, d: (
        F(B, N) + 4 * s - F(1, 2) - 5 * d + 1 - x - c - delta * (2 - 2 * c + 3 * s - d)
    )
    assert coeff(hi, x - hi) > 0 and coeff(m, 0) > 5 * hi / 2 + F(".04")
    assert coeff(lo, x - lo) > -F(".035")
    q = hi - m
    assert 2 * q <= m and 3 * q <= F(3, 2) * (x - F(".211"))
    assert F(3, 4) * (2 * F(".034") + 4 * F(".013")) == F(".09")
    sigma = F(805, 2692)
    assert F(15,2) + 2*sigma > 8
    assert F(160,673)+F(13,96) < F(3,8)
    assert F(5,4) - F(640,673) == sigma
    assert F(1,4) < F(320,673) < F(1,2)
    assert 1 - F(5,16) - F(8,3)/4 > 0
    assert F(3,4)*(1-2*c-nu/2)**2 + pol(F(".353")) > 0
    wt = c - 3*m - 8*(m-hi/2)
    assert wt + F(3,2)*(x-F(".211")) < 0
    assert wt + (F(1,2)+2*sigma)*(hi-m) < 0
    assert pol(x) > 0 and (m - hi / 2) ** 2 > (x - c) ** 2
    H0 = 1 - x - hi
    assert (1 - hi - nu) / 2 > F(".353")
    assert m - hi / 2 > nu / 4 and H0 - nu / 2 > F(".31")
    assert a0 > (q + F(".75") * nu) / 2 + 2*eta * nu
    assert F(".75") * (1 - 2 * c) ** 2 + pol(H0) > 0
    assert (1 - 2 * c) / 4 > F(5, 16) * nu
    assert pol(H0) > -F("1.25") * F(".12") ** 2
    for eps, extra in RANGES:
        G = a0 / 2 + extra
        assert 2 * G + m - hi / 2 > a0 + F(".125") * q + F("1.0625") * eps
        loss = (1 - x - lo + F(".03")) / 2 - x / 4 - (H0 - eps / 2) / 8 + 3 * eps / 16
        assert G > loss + F(".035") + eps / 2
        Xgain = a0 + G - (F(".061") + F(".045") + F(".01"))
        Yloss = loss + F(".0409") + eps / 2 + eps / 16 + F(".02") + F(".75") * F(".048")
        assert Xgain > 0 and G + F(".32") * Xgain > Yloss + F(".035") / 5
    print("support, rounding and shift estimates verified")
    assert 3*lo + 2*g > 2*x
    assert (
        F(B, N)
        - c
        + 6 * F(M, N)
        - F(7, 2) * (F(".244") - F(M, N))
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
    assert pol(1 - x - hi) > -F(3, 4) * F(".155") ** 2
    assert pol(1 - x - hi) > -F(5, 4) * F(".12") ** 2
    assert 1 - x - hi - 3 * F(".41") / 4 - F(".12") / 4 > 0
    assert pol(F(".41")) > -F(5, 4) * F(".05") ** 2
    assert 1 - x - hi - 3 * x / 4 - F(".05") / 4 > 0
    assert 4 * c - 2 * x > 4 * (2 * F(M, N) - F(".211")) + 2 * (hi - F(M, N))
    assert 1 - x > c - x / 2 + (x - F(M, N)) / 2 + F(1, 140)
    assert (1 - x) / 2 > (x + F(".12")) / 8 + F(".05") + F(".022") / 2 + F(".02") + F(
        ".048"
    ) / 2


def source_expansions():
    """Independent reconstruction of the two finite coefficients.

    After division by n^2, the expressions are polynomials of degree at
    most two in each variable. On a three-point grid equality checks
    the entire polynomial, without requiring the grid values to be
    feasible configurations. The arithmetical identities alone do not
    justify the geometric bounds used as inputs.
    """
    delta = F(1, 4)
    eta = F(1, 2) - delta
    grid = [F(0), F(1, 3), F(1)]
    for nu in grid:
        adjusted = c + delta * nu
        K = c - eta * nu
        for H in grid:
            # Balanced proxy in (1). The remaining imbalance gain
            # is nonnegative and is handled analytically.
            b = 1 - H
            arm = (H - nu) / 2
            direct = (
                (b - K + arm) ** 2
                + (b - 2 * K + 2 * arm) ** 2
                + nu * (b - 2 * K + 2 * arm)
                - b * (b - nu) / 2
            )
            exact = (
                exact_pol(H)
                + nu * ((1 - H) / 2 - (6 - 10 * c - H) * delta + 1 - 2 * c)
                + nu**2 * (5 * delta**2 - 2 * delta)
            )
            assert direct == exact
            assert b - 2 * K + 2 * arm == 1 - 2 * adjusted
        for s in grid:
            for d in grid:
                # P(6), P(8), with restored endpoint counts.
                # Drop r^2/4 and the cut remainder on both sides.
                S = s + nu
                H = S + d
                b = 1 - H
                endpoint = 1 - x - c + F("1.75") * nu
                lengths = (S * S + nu * H - nu * S - nu * nu) / 2 - d * nu
                total_a = S * K - lengths
                ties = 2 * S * b - 3 * total_a
                reversals = (S - nu) * (b + nu) - 2 * total_a + endpoint * nu
                other_near = d * (b - K) + d * d / 4 - d * nu / 2
                outside = (b - K) * (b - K - nu)
                direct = ties + reversals + other_near + outside - b * (b - nu) / 2
                coefficient = (
                    F(B, N)
                    + 4 * s
                    - F(1, 2)
                    - 5 * d
                    + 1
                    - x
                    - c
                    - delta * (2 - 2 * c + 3 * s - d)
                )
                constant = F(9, 4) - F(".25") + delta**2 - 3 * delta
                assert constant > 0
                exact = (
                    F(A, N * N)
                    + F(B, N) * s
                    + (c - 3 * s) * d
                    - d * d / 4
                    + nu * coefficient
                    + nu**2 * constant
                )
                assert direct == exact
    print("source expansions agree as quadratic polynomials")


def simple():
    # Initial lower bound u > .228.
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
    p = F(".034")
    q = F(".013")
    # The function is concave in H, then concave in nu at either endpoint.
    for top, extra in RANGES:
        for nu in [F(0), top]:
            for H in [F(".353"), x - nu / 2]:
                R = 1 - hi - 7 * H / 4
                S = 1 - hi + g - 2 * H
                for i, T in enumerate([R, S], 1):
                    bound = (
                        pol(H) + tan(R, p) + 2 * tan(T, q) - (p / 2 + i * q) ** 2 / 5
                    )
                    bound += nu * ((c - x / 2) / 2 + extra - F(".09") - 3 * nu / 4)
                    assert bound > 0, (top, nu, H, i, bound)
    print("both short: endpoint bounds verified")


def reverse():
    split = F(".236")
    for case in range(128):
        mode = case % 64
        left, right = (lo, split) if case < 64 else (split, hi)
        table = [
            [25059, 64544, 359, 216, 158, 171, 416, 592, 506, 347],
            [23463, 67940, 306, 187, 108, 334, 509, 498, 377, 222],
            [33511, 93872, 388, 184, 139, 436, 509, 489, 442, 446],
            [25700, 65925, 406, 140, 138, 430, 473, 488, 463, 323],
            [29727, 79646, 375, 157, 111, 471, 455, 484, 432, 344],
            [32317, 85276, 383, 165, 127, 450, 468, 492, 445, 311],
        ] if case < 64 else [
            [26216, 60493, 385, 218, 170, 175, 427, 598, 499, 329],
            [24826, 58165, 307, 210, 128, 356, 516, 511, 373, 259],
            [35511, 85326, 409, 220, 149, 462, 505, 489, 445, 445],
            [28704, 60735, 409, 162, 157, 453, 530, 498, 474, 351],
            [29517, 65749, 376, 161, 139, 446, 505, 442, 469, 361],
            [33097, 71382, 383, 185, 150, 449, 501, 501, 453, 347],
        ]
        coeff = table[
            (
                0
                if mode & 1
                else (
                    1
                    if mode & 16
                    else 2
                    if not (mode & 2)
                    else 3
                    if not (mode & 8)
                    else 5
                    if mode & 32
                    else 4
                )
            )
        ]
        lam, mu, p, q, t, s, k, l, d, e = [F(r, 10000) for r in coeff]
        assert 0 < lam < 4 and mu > 5 and lam >= F(".32") * mu
        assert 0 <= p <= F(".0409") and 0 <= q <= F(".022")
        assert 0 <= t <= F(".02") and 0 <= s <= F(".048")
        assert 0 <= l <= F(".061") and 0 <= e <= F(".045")
        assert k >= 0 and d >= 0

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
            block = F(A, N * N) + F(B, N) * u + (c - 3 * u) * j + j * j + r * r / 4
            atX = (
                pol(P)
                + 3 * a * a / 4
                + tan(V1, k)
                + 2 * tan(V2 if mode & 1 else V1, l)
                + 2 * tan(V2 - V1 if mode & 32 else V1, F(".01"))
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
            # The stated homogeneous quadratic must be independent
            # of u. Check the diagonal and mixed quadratic terms.
            for i in range(5):
                for j in range(i, 5):
                    H, P, a, b, r = [F(int(z == i) + int(z == j)) for z in range(5)]
                    quad = (
                        mu * (F(5, 16) * (H + 3 * b / 5) ** 2 + F(6, 5) * b * b)
                        + (1 - lam / 4) * P * P
                        + 3 * lam * a * a / 4
                        + r * r / 4
                    )
                    linear = h * H + w * P + aa * a + bb * b + rr * r
                    assert value(u, H, P, a, b, r) == at(0, 0) + linear + quad
            return (
                at(0, 0)
                - (F(4, 5) * h * h + F(5, 24) * (bb - 3 * h / 5) ** 2) / mu
                - w * w / (4 - lam)
                - aa * aa / (3 * lam)
                - rr * rr
            )

        end1 = minimum(left)
        end2 = minimum(right)
        assert 2 * minimum((left + right) / 2) >= end1 + end2
        assert min(end1, end2) > F(".00015")
    print("reverse 128 pairs of minima all > 3/20000")


if __name__ == "__main__":
    check_inputs()
    source_expansions()
    simple()
    reverse()
    long()
