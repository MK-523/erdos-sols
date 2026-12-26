# A coupled bound of 177/500 with additive loss 1/3

**Proposed theorem.** Every set of $n\ge2$ planar sites with no three collinear satisfies
$$
 \boxed{\displaystyle D(P)>\frac{177}{500}n-\frac13 .}
$$
This computer-assisted argument is for review. It uses the written reductions of [Coupled.md](Coupled.md), [Paired.md](Paired.md) and [Tangent.md](Tangent.md) with an independent set of numerical certificates. None of the previous numerical estimates is required.

## Geometric reduction

Use $C=177/500$. For a least counterexample the argument of [Coupled.md](Coupled.md), §1 gives $k\ge n/3$, $\alpha=k/n\le C-u/3$, $u=1/n$, and $H\le9C-3=0.186$. Thus $(3C-1)n\ge1$, which gives $n\ge17$.

Use the deletion bound of §2 there and the improved truncation estimate (1) of [Paired.md](Paired.md). If the radial variance $t$ is at least 8 then
$$
 \frac{55^2}{72^2}\le\left(\frac{t-9/8}{1+t}\right)^2
 \le (9C-3)\left(8C(1+(9/16)^4)+\frac{16(C-1/3)}{17(1+t)}\right)
 <0.580,
$$
which is impossible. Hence $0\le t<8$.

On each interval of $t$, use (7)–(8) of [Coupled.md](Coupled.md), choosing the penalty of its §3 or that of [Tangent.md](Tangent.md), §1. The latter replaces the bound for a pair of targets $v,v'$ by
$$
 v\cdot v'\ge -A|v|^2|v'|^2-1/(4A),\qquad A>0,
$$
and gives
$$
 \Pi_A=\frac{t(j-A)^2+t^2(w-A)^2/2}{G-A-1/(4A)}
$$
when the denominator is positive. This penalty is convex in $t$. Hence for the necessary inequality (8) it still suffices to check strict positivity at the two endpoints, each with $u=0$ and $u=1/17$. The choice of penalty is constant on the rectangle. The local test (7) is unchanged.

## Verification

The [records](affine354.txt) use the same 79-integer format as the coupled test, except the seventh entry now gives $A$ in units of $10^{-8}$. Zero denotes the original penalty. The first interval begins at zero. The last ends at $9.5$, beyond what we need. To find the records we interpolated neighboring coefficient vectors, changing interval endpoints and optimizing the penalty. The checker does not infer validity of an interpolation from the original vectors. Each resulting polynomial is checked directly.

Run **node check_affine354.cjs**. The [driver](check_affine354.cjs) checks the variance bound, parameter constraints, coverage and corner signs. It imports the integer Bernstein verifier from [check_coupled.cjs](check_coupled.cjs) for each entire local domain. The V8 run on the repository input passed all 59 records with 421,515 boxes to depth 22. The minimum corner margin times $10^8$, rounded down, was 1,086. This contradicts the necessary inequality and proves the proposed estimate subject to the geometric deductions and arithmetic verification.
