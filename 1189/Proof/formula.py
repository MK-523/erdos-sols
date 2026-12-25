"""Reference translation of E1189.explicitM from FixedAll.lean.

WARNING: Never call explicitM(k) for k >= 5 on real hardware. Intermediate
integers already exceed practical storage by many orders of magnitude at k=5.
The formula uses a fixed number of operations on unbounded natural numbers.
It is a mathematical expression, not a practical algorithm. Only k >= 5
correspond to minima. Run test_formula.py for tiny primitive examples.

Python spellings: pmul_cut = pmul', pass_mask = pass. Names and argument
order otherwise follow the Lean definitions. All arguments are naturals.
"""


def sub(x, y):
    return max(x - y, 0)


def div(x, y):
    return x // y if y else 0


def rem(x, y):
    return x % y if y else x


def stripe(N, b, s, r):
    return div(2**(s*b*N) - 1, 2**(s*b) - 1) * ((2**s - 1) * 2**(s*r))


def ones(N):
    return 2**N - 1


def rev(N, w):
    return ones(N) ^ w


def lowMask(N, b):
    return ones(N*b) ^ stripe(N*b, b, 1, sub(b, 1))


def anyBit(N, b, w):
    low = lowMask(N, b)
    return w | ((w & low) + low)


def marker(N, s):
    return stripe(N*s, s, 1, sub(s, 1))


def collapse(N, b, s, w):
    return anyBit(N, b*s, marker(N*b, s) & w)


def every(N, b, s, w):
    return rev(N*b*s, collapse(N, b, s, rev(N*b*s, w)))


def laneCycle(N, Q, s, b, Y):
    R = Q**s
    cycle = div(sub(R, 1), sub(Q, 1)) * Y * div(sub((R**b)**N, 1), sub(R**b, 1))
    return rem(cycle, Q**N)


def rising(R, b):
    return div(sub(b * R**b, R * div(sub(R**b, 1), sub(R, 1))), sub(R, 1))


def falling(R, b, B):
    d = sub(R, B)
    return div(sub(R**b, B**b), d) + div(1, d + 1)


def ladder(N, w, s, b):
    return laneCycle(N, 2**w, s, b, rising((2**w)**s, b))


def ladderPow(N, w, s, b, B):
    return laneCycle(N, 2**w, s, b, falling((2**w)**s, b, B))


def equalLane(N, w, X, Y):
    return rev(N*w, anyBit(N, w, X ^ Y))


def maskLane(N, w, r):
    return stripe(N, w, 1, 0) * ones(r)


def cropLane(N, w, u, r, X):
    return (X // 2**u) & maskLane(N, w, r)


def G(N, Q, s):
    return div(sub((Q**s)**N, 1), sub(Q**s, 1))


def mask(N, Q, s):
    return sub(Q, 1) * G(N, Q, s)


def pmul(N, w, X, Y):
    Q = 2**w
    A = (Y * G(N, Q, N)) & mask(N, Q, N + 1)
    D = (X * A) & mask(N, Q, N + 2)
    return D * G(N, Q, N + 1) // Q**((N + 1)*sub(N, 1)) % Q**N


def pmul_cut(N, w, X, Y):
    size = (2**w)**N
    return pmul(N, w, X % size, Y % size)


def legality(N, w, p, I, H, Di, Dh, Z):
    return (rev(N*w, equalLane(N, w, cropLane(N, w, 1, p, Di), 0))
            & equalLane(N, w, cropLane(N, w, p, 1, Di + Z), 0)
            & (equalLane(N, w, I, H) | rev(N*w, equalLane(N, w, Di, Dh))))


def matchesMask(N, w, I, H, M, Ai, X):
    return rev(N*w, equalLane(N, w, I, H)) & equalLane(N, w, M + Ai, X)


def extract(N, w, p, r, D, P):
    return cropLane(N, w, p*sub(r, 1), p, pmul_cut(N, w, D, P))


def total(B, k):
    return B * B**k * (k + 1) * B**k * 2**k * 2**k * k


def width(p, k):
    return 2*(p*(k + 1) + k) + 2


def law(p, k):
    B = 2**p
    L = B**k
    N = total(B, k)
    w = width(p, k)
    s = k * 2**k * 2**k * L
    I = ladder(N, w, 1, k)
    H = ladder(N, w, s, k + 1)
    M = ladder(N, w, s*(k + 1), L)
    Z = ladder(N, w, s*(k + 1)*L, B)
    Pi = ladderPow(N, w, 1, k, B)
    Ph = ladderPow(N, w, s, k + 1, B)
    Di = extract(N, w, p, k, M, Pi)
    Dh = extract(N, w, p, k + 1, M, Ph)
    return legality(N, w, p, I, H, Di, Dh, Z)


def hit(p, k):
    B = 2**p
    N = total(B, k)
    w = width(p, k)
    I = ladder(N, w, 1, k)
    Q = ladder(N, w, k, 2**k)
    X = ladder(N, w, k*2**k, 2**k)
    A = ladder(N, w, k*2**k*2**k, B**k)
    H = ladder(N, w, k*2**k*2**k*B**k, k + 1)
    D = ladder(N, w, k*2**k*2**k*B**k*(k + 1), B**k)
    P = ladderPow(N, w, 1, k, B)
    Di = extract(N, w, p, k, D, P)
    Ai = extract(N, w, p, k, A, P)
    M = pmul_cut(N, w, Di, Q)
    return matchesMask(N, w, I, H, M, Ai, X)


def winMask(J, L, R, k, w, V):
    by_i = collapse(J*L*R*R, k, w, V)
    by_q = collapse(J*L*R, R, k*w, by_i)
    by_x = every(J*L, R, R*k*w, by_q)
    return collapse(J, L, R*R*k*w, by_x)


def lawMask(J, L, R, k, w, U):
    by_i = every(J*L*R*R, k, w, U)
    by_q = every(J*L*R, R, k*w, by_i)
    by_x = every(J*L, R, R*k*w, by_q)
    return every(J, L, R*R*k*w, by_x)


def span(B, k, w):
    return B**k * 2**k * 2**k * k * w


def pass_mask(B, k, w, U, V):
    J = B * B**k * (k + 1)
    F = span(B, k, w)
    wins = winMask(J, B**k, 2**k, k, w, V)
    return lawMask(J, B**k, 2**k, k, w, U) & rev(J*F, wins ^ stripe(J*F, k + 1, F, k))


def flags(B, k, w, U, V):
    F = span(B, k, w)
    ok = every(B * B**k, k + 1, F, pass_mask(B, k, w, U, V))
    return collapse(B, B**k, (k + 1)*F, ok)


def strideZ(B, k, w):
    return B**k * (k + 1) * span(B, k, w)


def readout(B, S, V):
    selected = V & marker(B, S) & ones(B*S)
    return sub(B, rem(selected // 2**sub(S, 1), ones(S)))


def value(p, k):
    B = 2**p
    s = width(p, k)
    return readout(B, strideZ(B, k, s), flags(B, k, s, law(p, k), hit(p, k)))


def explicitM(k):
    """Guard the reference translation against accidental full evaluation."""
    if k >= 2:
        raise ValueError("Packed arithmetic exceeds practical memory. See FixedStraight.lean.")
    return value(k, k)


if __name__ == "__main__":
    raise SystemExit("Reference only. Full evaluation is infeasible. Run test_formula.py.")
