# Varying the missing-witness estimate

**Proposed reduction.** To prove $D(P)>141n/400$ for every set of $n\ge4$ planar points with no three collinear, it suffices to rule out a least counterexample at one of the thirteen orders
$$
 71,88,105,108,122,125,142,159,162,176,179,193,196.
$$
Here we handle all other orders. This is a written geometric reduction with exact numerical certificates.

## 1. A family of energy penalties

Use [Coupled.md](Coupled.md), §§1, 3 and 4. For every parameter $A>0$ and two targets $p,p'$ with centered squared radii $r,r'$,
$$
 p\cdot p'\ge-\sqrt{(1+r)(1+r')}\ge -A(1+r)(1+r')-1/(4A).
$$
Thus the kernel subtracted against the missing-witness count $c_{pp'}$ is at least
$$
 G-A-\frac1{4A}+(j-A)(r+r')+(w-A)rr' .
$$
Write $D_A=G-A-1/(4A)$. The linear and quadratic terms are orthogonal over independent target pairs, with $\mathbb E(r+r')^2=2t$ and $\mathbb E(rr')^2=t^2$. With $c^2\le2c$ and $\Delta=\mathbb E c$ the excess in (5) is bounded by
$$
 -D_A\Delta+\sqrt{2\Delta}\sqrt{2t(j-A)^2+t^2(w-A)^2}.
$$
Whenever $D_A>0$, maximizing over $\Delta\ge0$ permits the replacement
$$
 \boxed{\displaystyle
 \Pi_A=\frac{t(j-A)^2+t^2(w-A)^2/2}{G-A-1/(4A)}.} \tag{1}
$$
The original penalty in (5) is also available. The parameter $A$ affects only the averaged test. The local inequality is unchanged.

## 2. Finite reduction

Set $C=141/400$. Let $P$ be a least counterexample and write $k=D(P)$, $u=1/n$, $\alpha=k/n$. For $n\ge667$, [Paired.md](Paired.md) gives $k>0.353n-1/3>Cn$. By [Uniform19.md](Uniform19.md) and [Order54.md](Order54.md), we know $k\ge19n/54$ and $k\ge20$ at order 54. Enumerating the integral possibilities leaves the thirteen orders above and 59 more from 210 to 661. Each has $k=\lfloor Cn\rfloor$.

Consider one of these 59 larger orders. As in [CenteredTail.md](CenteredTail.md), for any $s\ge0$ delete the $i$ sites with centered squared radius greater than $s$. The number of labels with $d^2>4(1+s)$ is at most $\lfloor Ci\rfloor$ by minimality and the two-short-length estimate for at most three survivors. The centered tail calculation yields
$$
 \langle(\lambda-2)_+^2\rangle\le16\beta_n t,\qquad
 \beta_n=10^{-8}\left\lceil10^8\max_{1\le i<n}
 \frac{\lfloor Ci\rfloor(n-i)}{ni}\right\rceil.
$$
For the variance cutoff we instead use the ordinary tail $C\mathbb P(f_x>b)+Cu\mathbf1_{b<1}$ as in that note.

The diameter has mean degree at most $2(2k+1)/n$ by Altman's bound on the hull and the diameter count in [Order37.md](Order37.md). Therefore
$$
 H\le9\alpha-3+3u-u(3-4\alpha-2u)^2<0.175
$$
by direct substitution at these orders. If $t\ge149/20$, [Paired.md](Paired.md) would give
$$
 0.560<\left(\frac{t-9/8}{1+t}\right)^2
 \le0.175\left(8C(1+(9/16)^4)+16C/(210(1+t))\right)<0.545,
$$
a contradiction.

## 3. Records and verification

Use the [new first record](origin.txt) from zero to $0.12$ and the [paired records](paired.txt) after that, shortening the first paired interval to $[0.12,0.18]$. The local test (7) depends on the upper endpoint only, so that shortening requires no new local computation.

At each interval use (8) of [Coupled.md](Coupled.md) with $C-u/3$ replaced by the actual $\alpha$ and the final tail coefficient $C$ replaced by $\beta_n$. The [program](check_tangent.cjs) tries the original penalty and (1) at $A=i/200$ for $1\le i\le200$. It requires a **single** admissible penalty to make the right side strictly positive at both endpoints. Thus concavity excludes every point of the interval, even though different intervals or different orders may use different penalties.

Run **node check_tangent.cjs** after the cited prerequisites, in particular **node check_paired.cjs**. The new local test passed in V8 with 26,091 boxes to depth at most 21. On the 59 orders and 46 intervals, the smallest selected margin times $10^8$, rounded down, was 260,331. This proves the reduction subject to review of the written arguments.
