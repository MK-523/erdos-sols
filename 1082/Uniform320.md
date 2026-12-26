# A uniform bound of 113/320

**Proposed theorem.** Every set $P$ of $n\ge4$ planar points with no three collinear determines at least
$$
 \boxed{\displaystyle D(P)\ge\frac{113}{320}n=0.353125n}
$$
distinct positive distances. This is a computer-assisted partial result on [Erdős problem 1082(i)](https://www.erdosproblems.com/1082). The proof uses no asymptotic assumptions. It bypasses the chain of previous uniform bounds above $7/20$.

## 1. Initial exclusions

Suppose there is a least counterexample, and set $k=D(P)$, $\alpha=k/n$, $u=1/n$. By [Affine354.md](Affine354.md),
$$
 0.354n-1/3<k<113n/320 .
$$
Thus $n<381$ and necessarily $k=\lfloor(113n-1)/320\rfloor$. Use [Through100.md](Through100.md) up to $n=100$. The additional individual exclusions are as follows.

| $n$ | Lower bound for $k$ | Input |
|---|---:|---|
| 17 | 7 | [Maximum planar six-distance sets have size 13](https://arxiv.org/pdf/1804.06040) |
| 34 | 13 | [Order34.md](Order34.md) |
| 37 | 14 | [Order37.md](Order37.md) |
| 51 | 19 | [Orders68.md](Orders68.md) |
| 54 | 20 | [Order54.md](Order54.md) |
| 68 | 25 | [Orders68.md](Orders68.md) |

For 51 and 68, replace the appeal to Uniform19 in that proof by minimality here. Through100 forces $k=6n/17$ at both orders under the contrary assumption. Each smaller set of size $m\ge4$ has at least $113m/320>6m/17$ distances, giving the required deletion estimate directly. This leaves 42 orders, the smallest 57 and the largest 354. They are enumerated by [check_320.cjs](check_320.cjs).

## 2. Tail and variance

Use the notation of [Coupled.md](Coupled.md). For $1\le i<n$ write
$$
 K_i=\lfloor(ki-1)/n\rfloor,\qquad K_0=0.
$$
Every proper subset of size $m\ge4$ has **strictly more** than $\alpha m$ distances since $\alpha<113/320$. Hence deletion of $i$ points leaving at least four loses at most $K_i$ labels. In particular two deletions preserve all labels.

As in [Orders196.md](Orders196.md), at least two labels have $d^2\le4$. The diagonal and any one label have total probability at most $(1+\sqrt{3(n-1)})/n<1/2$ and the mean squared distance is two. If $i$ points have $f_x>b$, then for $b\ge1$ at most $K_i$ labels have $d^2>4b$. This includes the case of at most three survivors since $k-2<\alpha(n-3)$, and $i<n$ since $\mathbb E f_x=1$. For $0\le b<1$, at most $\alpha i+\alpha$ labels exceed this threshold. Indeed with two or three survivors one label remains, and $2\alpha<1$.

The integral calculation in [Order37.md](Order37.md), §1 now gives
$$
 \langle(\lambda-2)_+^2\rangle\le16\beta t,\qquad
 \beta=S^{-1}\left\lceil S\max_{1\le i<n}\frac{K_i(n-i)}{ni}\right\rceil,\qquad S=10^8.
$$
The hull has at most $2k+1$ vertices. Thus with $l=(4k+2)/n$ the diameter column has mean degree at most $l$ and empty fraction at least $1-l/2$. Using the witness count and [Paired.md](Paired.md) gives
$$
 H\le9\alpha-3+3u-u(3-l)^2,\qquad
 (t-9/8)_+^2\le H\left(8\alpha(1+(9/16)^4)(1+t)^2+16\alpha u(1+t)\right).
$$
Divide the second inequality by $(1+t)^2$. For every candidate the program checks the increasing left side exceeds the decreasing right side at $t=8$. Thus $t<8$. The spatial bounds are those of [Orders196.md](Orders196.md), equation (3), using the first bound in [Radius.md](Radius.md).

## 3. Reusing the local tests

Use all 59 records of [Affine354.md](Affine354.md) and all 24 of [Orders196.md](Orders196.md). Each local proof at upper endpoint $T$ works all the way down to $t=0$ since $U\le0$. The old lower endpoints and order ranges were needed for averaging and coverage only. We recompute both. Everywhere in the averaged tests use the actual $\alpha=k/n$ and the tail coefficient $\beta$ above. The shifts $A$ remain as stored.

In an Orders196 record write $l_0=4(141/400)+2/n_0$. The local diameter term is still
$$
 h_D+p_D(l_0-a)+q_D(\mathbf1_{a=0}-1+l_0/2).
$$
Its mean on that column is at least
$$
 h_D+(l_0-l)(p_D+q_D/2),
$$
even for $l>l_0$. Thus add $u$ times this expression to the affine margin of [Coupled.md](Coupled.md), equation (8), with the substitutions above and the penalty of [Tangent.md](Tangent.md). An ordinary affine record needs no such correction.

For records with bounded radius range $[0,X_0]$, further restrict the upper endpoint to $t\le(X_0^2-1)^2/(n-1)$, rounding down to a multiple of $1/S$. The checker finds a lower endpoint by binary search and tests both ends. It subtracts one unit of $1/S$ before rounding down the diameter correction and requires at least two units in the resulting margin, covering signed truncation in the uncorrected part. The true margin is concave, so positivity at the two tested endpoints suffices regardless of the search method.

Finally partition $[0,8]$ at all resulting endpoints. For each subinterval $[t_0,T]$, the records used throughout that subinterval must cover all diameters in
$$
 \sqrt{3+t_0}\le D_\ast\le\sqrt{4+4\sqrt{(n-6)T/6}} .
$$
This follows the union test of Orders196. An eligible affine record covers the entire diameter range.

## 4. Reproduction

After checking [Through100.md](Through100.md) and its inputs, run the following commands in this directory with Node.js supporting BigInt.

```sh
node check_34.cjs
node check_37.cjs
node check_54.cjs
node check_68.cjs
node check_affine354.cjs
node check_196.cjs
node check_320.cjs
```

The last program reuses the local proofs in the previous two checks. The exact V8 run with the repository files in memory certified coverage for all 42 orders. Thus there is no least counterexample to the stated bound, subject to review of the mathematical reductions and the verifiers. The target $\lfloor n/2\rfloor$ remains open in general.
