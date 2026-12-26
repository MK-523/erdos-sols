"""Check the numerical constants in Flow.md, Cutoff.md and Five.md.

These are arithmetic checks, not a formal verification of the proofs.
"""
from fractions import Fraction as Q
from math import isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("comparison failed")


def rho(k):
    return Q(k, 100) if k <= 10 else Q(1)


def p(k):
    if k < 2:
        return Q(1)
    if k <= 10:
        return Q(3, 4)
    if k == 11:
        return Q(9999, 10000)
    return Q(2, (k-10)*(k-9))


def A(k):
    return 120-k if k <= 10 else 2+Q(2, k-10)


def main():
    d = 10**18
    alpha = Q(247, 1000)
    check(alpha/(1-2*alpha) < Q(489, 1000))
    check(4*alpha*(1-2*alpha) < (Q(955, 1000)-alpha)**2)
    check(Q(272, 100)**41 < d and 2*d < Q(2718, 1000)**43)
    check(2*d*Q(955, 1000)**4100 < Q(1, 10**6))
    check(4*4301*2**4300*10**6 < d**100)
    check(50*4301*2**4300 < 10**1300)
    check(Q(2455, 10000)*(1+Q(2*4300, d)) < alpha)
    check(1-2*Q(489, 1000)-Q(3, 10**6) > Q(2, 100))

    alpha = Q(246, 1000)
    delta = 2*alpha
    check(Q(2455, 10000)*(1+Q(4*10**6, d)) < alpha)
    check(4*delta*(1-delta) == 1-Q(256, 10**6))
    check(2*d*10**6 < 2**128)
    ratio = alpha/(1-2*alpha)
    z = [Q(1), ratio]
    for k in range(1, 11):
        z.append(z[-1]*ratio*(1+rho(k)))
    total = sum(z[:11]) + z[11]/(1-2*ratio)
    check(total < Q(1975, 1000))
    check(1-1/total < Q(494, 1000))
    print("Cutoff stationary mass on positive states", float(1-1/total))
    for k in range(51):
        if k:
            check(A(k)+p(k-1) <= A(k-1))
            check(A(k)*(1-p(k+1))*rho(k+1)/rho(k)+p(k+1) <= A(k+1))
        if k <= 10:
            check(A(k)*(1-rho(k+1))/(1-rho(k))+p(k) <= A(k))
            check(delta*A(k) < 60)
    tail = sum(60**k for k in range(11))+60**11/(1-2*delta)**2
    check(tail < 2*10**24)
    check(tail*(1+1/delta)*10**6 < d**100)
    check(1-2*(Q(494, 1000)+Q(2, 10**6)) > Q(1, 100))
    check(300*tail < 10**27)
    print("Cutoff upper bound for B_*", float(tail))

    for u, gap_loss in [(10**1600, 10**1300), (10**60, 10**27)]:
        m = 10**22*u
        cost = 1+Q(4*gap_loss*2*d*(10**27+1), m)
        check(cost/(1-Q(1, 10**6)) < Q(10001, 10000))
    check(10**27 * 6 * Q(1, (d-1)**199) < Q(1, 10**12))
    for g in (d, 2*d):
        check((10**27+1)*8*2*g**101*Q(2, g)**200 < Q(1, 10**12))

    coverage = Q(0)
    largest = Q(0)
    for i in range(1, 246):
        beta = Q(i, 1000)
        B = beta + Q(1, 1000)
        check((beta+Q(5, 10000))*(1+Q(1, d)) <= B < Q(1, 4))
        root = isqrt(10**12*(1000-4*(i+1))//1000)
        lower = (1+Q(root, 10**6))/2
        check((2*lower-1)**2 <= 1-4*B)
        coverage += Q(497, 100000)*lower/Q(10001, 10000)
        base = Q(10001, 10000)**2*(Q(497, 500)*beta+Q(1, 10**9))/(beta-Q(2, 10**6))
        largest = max(largest, base)
    check(coverage > 1)
    check(largest < Q(997, 1000))
    print("Lower bound on phase coverage", float(coverage))
    print("Largest base after sampling witnesses", float(largest))
    adjusted = coverage * Q(4881, 4970)
    check(adjusted > Q(100024, 100000))
    adjusted_base = (Q(10001, 10000)**2*(Q(4881, 4900)+Q(1, 10**6))
                     / (1-Q(2, 10**4)))
    check(adjusted_base < Q(997, 1000))
    print("Lower bound on phase coverage for factor 4.9", float(adjusted))
    print("Largest base for factor 4.9", float(adjusted_base))
    N = d//2
    check(N < Q(2718, 1000)**42)
    check(200*42 + 2 < Q(N, 10**10))
    check(200*42 < Q(N, 2*10**6))
    check(200*42 + 1 < Q(N, 10**6))
    print("All listed checks passed.")


if __name__ == "__main__":
    main()
