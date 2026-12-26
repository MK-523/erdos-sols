# A sublinear number of ordered progressions and one density-one set

**Theorem.** For every function $H:\mathbb N_0\to\mathbb N_0$ there is a bijection $f:\mathbb N_0\to\mathbb Z$ with all of the following properties.

* The number $A_f(N)$ of ordered nonconstant four-term arithmetic progressions inside $[-N,N]$ satisfies $A_f(N)=o(N)$. Both directions count.
* Every occurrence $a,b,c,d$ has $|b-a|>H(|a|)+2|a|$.
* The order contains no five-term progression.

Consequently one can omit a single set of integers of symmetric density zero and obtain an order of the remaining density-one set with no four-term progression. These results leave open the existence of a four-term-free order **on all of** $\mathbb Z$.

## What Lean checks

| File | Result |
| --- | --- |
| [Thin.lean](Thin.lean) | Finite supports with controlled exits for the map $b\mapsto 3b-2a$, uniformly over the earlier values $a$. |
| [ThinOrder.lean](ThinOrder.lean) | Growth of nested supports, existence of the block index, injective ranking, and the positions of every surviving occurrence. |
| [ThinCount.lean](ThinCount.lean) | The theorem `sublinear` constructs a bijection and proves the general integer-budget bound by assigning distinct labels to distinct pairs of initial values. |
| [ThinExample.lean](ThinExample.lean) | Theorem `few` discharges the hypotheses for $F(N)=N$. The result is unconditional for every $H$. |
| [DensityOne.lean](DensityOne.lean) | Theorem `densityOne` gives a bijection and a density-zero exceptional set. Every ordered four-term progression in the full order ends in that exceptional set. |

A formal count tests **every duplicate-free list** of pairs $(a,b)$ occurring as the first two terms of such progressions in the box. These pairs determine $c,d$ uniquely, and the enumeration is injective. For every positive integer $K$ and all sufficiently large $N$, the length of any such list times $K$ is at most $F(N)$. The list of all pairs in the box is finite. This is the usual little-o claim when $F$ is eventually positive.

## The accounting behind the proof

This is a variant of the [ternary interval construction](Sublinear.md). For each block let $M$ bound the magnitude of all old points, let $R$ be a required coverage radius and let $q$ be the price of one label. Write $k=R$, $T=2\cdot3^k+M$, $A=3T+3M$ and
$$
B_j=\lfloor F(3^{k+j})/q\rfloor,\qquad D_0=0,\qquad
D_{j+1}=3D_j+B_{j+1}-B_j.
$$
The integer hypothesis `Divergence` says that for all $k,q,A$ with $q>0$, some $J$ has $D_J>A3^J$. Include all magnitudes through $T$ and all integer intervals
$$
[2\cdot3^{k+j}+M,\ A3^j-M-D_j],\qquad 0\le j\le J.
$$
The final interval is empty. When $b$ is included and $d=3b-2a$ is missing with $|a|\le M$, one has $|b|>T$. In any contributing interval $j$ the distance from $|b|$ to its upper endpoint is strictly below $B_{j+1}-B_j$. Thus one can assign $|b|$ a positive label in $(B_j,B_{j+1}]$ by adding one plus this distance to $B_j$. The label determines $|b|$, and it is at most $F(|d|)/q$.

In block $i$ choose $w=2M+1$, $q=4w(i+1)$ and take $R$ large enough that $F(R)\ge2w^2(i+1)$ and $R\ge8M+3\max_{s\le M}H(s)+1$. For $R_i\le N<R_{i+1}$ the occurrences whose first two terms are old cost at most $w^2$ labels. All others have the second term in block $i$ and the last outside it. They cost at most $2w\lfloor F(N)/q\rfloor$ labels, accounting for the signs and the first point. In total $A_f(N)(i+1)\le F(N)$.

Deleting the last values works because $|b-a|>2|a|$ forces $|a|<|b|<|c|<|d|$. Each deleted point in the box has an entire witness in the same box. Distinct deleted points give distinct initial pairs. The formal statement leaves the original permutation in place and restricts which values are kept. Reading the retained values in their original order gives the induced enumeration.

## Series form and scope

For any nondecreasing unbounded integer $F$, the series $\sum F(3^k)/3^k=\infty$ implies `Divergence`. Indeed $\sum_j B_j/3^j$ diverges for every fixed $k,q$ because rounding loses at most a summable geometric series. Partial summation then makes $\sum_j(B_{j+1}-B_j)/3^{j+1}$ diverge. Its partial sums are $D_J/3^J$. This analytic translation, the iterated-logarithm examples and the [matching lower bound within alternating binary blocks](Sublinear.md) are written arguments. The unconditional linear-budget case is proved entirely in Lean.

## Related work

The density-one conclusion is already known. [Geneson's August 2026 paper](https://arxiv.org/abs/2608.12604) obtains lower symmetric densities approaching one. [Lopez, Section 3.4](https://github.com/Alex-lop/erdos-195-197-paper#34-a-set-of-density-one-with-no-monotone-4-term-progression) gives a density-one example. [Ledesma Márquez, gauge_deletion](https://github.com/AbrahamCete/erdos-195-lean/blob/main/Erdos195/Universal.lean) obtains a deletion set of zero upper Banach density. [Prizmic](https://www.alphaxiv.org/abs/2612.erdos-195-density-one) retains every nonnegative integer as well as a density-one set of negative integers.

The quantity bounded here is the number of **all ordered occurrences with multiplicity** before deleting anything. Several progressions can share their last term. A bound on the number of exceptional values does not by itself bound how many progressions they account for. No priority claim is intended.
