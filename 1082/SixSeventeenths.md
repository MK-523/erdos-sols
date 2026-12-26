# A uniform six-seventeenths bound

**Proposed theorem.** For every set $P$ of $n\ge4$ points in the Euclidean plane with no three collinear, the number $D(P)$ of distinct positive distances satisfies
$$
 \boxed{\displaystyle D(P)\ge\frac6{17}n,\qquad D(P)>\frac{177}{500}n-\frac13.}
$$
This computer-assisted partial result on [Erdős 1082(i)](https://www.erdosproblems.com/1082) requires review. The numerical proofs here are separate from the asymptotic and concentric-circle arguments.

## 1. Minimality

The second claim is [Affine354.md](Affine354.md). Take a least counterexample to the first, and put $C=6/17$, $k=D(P)$, $u=1/n$, $\alpha=k/n$. Define
$$
 K_j=\left\lfloor(6j-1)/17\right\rfloor\quad(j\ge1),\qquad K_0=0.
$$
Thus $k\le K_n$. A deletion of $j\ge1$ points leaving at least four erases **strictly fewer** than $Cj$ labels by minimality, hence at most $K_j$. The strictness is relevant at multiples of seventeen.

From $n=315$ onward the affine estimate alone suffices, as $(177/500-C)315\ge1/3$. For smaller orders use [Uniform19.md](Uniform19.md) giving $k\ge19n/54$ and the separate [54-point bound](Order54.md) giving $k\ge20$ there. The integral possibilities left by these three estimates all have $k=K_n$ and fall in two groups.

| Group | Possible orders |
|---|---|
| 71 through 196 | 71, 88, 105, 108, 122, 125, 139, 142, 156, 159, 173, 176, 190, 193 |
| Above 196 | 207, 224, 241, 258 |

The first group is excluded by [Orders196.md](Orders196.md), including its check of the full variance and diameter ranges. We treat the second group below.

## 2. Four orders

Use [Coupled.md](Coupled.md) with the given $k,n$. The deletion estimate and the two-short-length calculation of [Orders196.md](Orders196.md) apply without change. In particular, with the notation of those notes, centering the tail gives
$$
 \langle(\lambda-2)_+^2\rangle\le16\beta_n t,\qquad
 \beta_n=10^{-8}\left\lceil10^8\max_{1\le j<n}\frac{K_j(n-j)}{nj}\right\rceil.
$$
For the cap on $t$ use the uncentered tail with error $Cu$ for thresholds below one. By the hull and diameter estimate (2) of [Orders196.md](Orders196.md),
$$
 H\le9\alpha-3+3u-u(3-4\alpha-2u)^2<0.177.
$$
As in [Paired.md](Paired.md), if $t\ge8$ then
$$
 0.58<\left(\frac{t-9/8}{1+t}\right)^2
 \le0.177\left(8C(1+(9/16)^4)+16C/(207(1+t))\right)<0.551,
$$
a contradiction.

## 3. Final interval verification

The local checks of [Affine354.md](Affine354.md) apply except for the following change. Replace its fourth record by the [additional record](bridge.txt) on $[0.22,0.226]$. Restrict the fifth record to start at $0.226$, keeping its upper endpoint fixed. Condition (7) of [Coupled.md](Coupled.md) uses only the upper endpoint because $U\le0$.

In (8) of that note use $\alpha=k/n$ in place of $C-u/3$ and $\beta_n$ in place of the final tail coefficient $C$. As in [Tangent.md](Tangent.md), for each order and interval certify a single penalty, either the original or (1) there, with strictly positive margins at both endpoints. The penalty is only needed after averaging. Changing it leaves the local polynomial tests intact. Concavity then contradicts (8) throughout $[0,8]$.

After the prerequisites, run **node check_617.cjs**. The [verifier](check_617.cjs) checks the integer reduction, the four variance bounds and endpoint margins, and the additional local polynomial. The computation in V8 on the repository data gave 12,039 boxes to maximum depth 21 for that polynomial. Across the four orders and 59 intervals the minimum selected margin times $10^8$ rounded down was 47,181. The preceding checks **node check_affine354.cjs** and **node check_196.cjs** gave 421,515 and 181,497 boxes, respectively.

This excludes every possible least counterexample to $D(P)\ge6n/17$. It leaves the conjectured $\lfloor n/2\rfloor$ bound open in general.
