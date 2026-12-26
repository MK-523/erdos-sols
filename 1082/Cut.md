# A binary linear test for a smallest counterexample

Let $P$ be a finite planar set of size $n$ with no collinear triple.
Write $D(X)$ for the number of positive distances in $X$.
Assume $P=A\sqcup B$ with $a=|A|\ge b=|B|>0$.
Let $u$ be the number of lengths occurring inside either part (their union),
$v$ the number across the cut, and $h$ the size of the intersection of those
two sets of lengths.

**Cut criterion.** If $D(A)\ge\lfloor a/2\rfloor$, then

$$
D(P)+h=u+v\ \ge\ \frac{a+b-1}{2}+\frac b{2a}.
$$

In particular $D(P)+h\ge\lceil n/2\rceil$. Only the larger part
needs a lower bound. No restriction on the relative position of the parts
is required.

## Proof

For each $p\in P$ group the points of $B\setminus\{p\}$ by their distances
from $p$. Let $T$ be the total number of nonempty groups, summed over pins.
A group of $j$ points contributes $\binom j2\ge j-1$ pairs with common
witness $p$. A pair in $B$ has at most two witnesses, since they lie on its
perpendicular bisector. Hence

$$
b(n-1)-T\le 2\binom b2,\qquad ab\le T\le av+bu.
$$

The last inequality bounds each pin in $A$ by the number of crossing
lengths, and each pin in $B$ by the number of internal lengths. Now
$2u\ge a-1$ gives

$$
2a(u+v)\ge 2ab+2(a-b)u\ge 2ab+(a-b)(a-1)=a(n-1)+b.
$$

This proves the criterion. The first counting step is the target-subset
argument of [Wu and Peng, §2](https://hexagonmath.org/pdf/2612.00264v1).
Their application uses parity and induction for average pinned distances
in the rational plane.

## Consequences

A smallest counterexample to part (i) has even size. From an odd one,
deleting any point preserves the violation. In a smallest counterexample,
every nontrivial cut must mix at least $\lceil n/2\rceil-D(P)$ lengths.
In particular, over $\mathbb F_2$, the equations

$$
x_p+x_q=x_r+x_s\qquad (|p-q|=|r-s|>0)
$$

must have rank $n-1$. Indeed, the constant assignments are solutions.
Any nonconstant solution would give a cut with $h=0$, and the larger
part satisfies the hypothesis by minimality. One only needs to compare
each segment with a single representative of its length. Equivalently,
one may use one binary variable per length and require the three variables
on every triangle to sum to zero. To reconstruct vertex labels, fix a
base vertex with label zero and use the labels of its incident lengths.
The triangle equations then recover all edges.

More generally, if at most $j$ length classes have to be removed from the
vertex system to obtain a nonconstant solution, then $D(P)+j\ge
\lceil n/2\rceil$ whenever the larger part of that solution satisfies
the hypothesis. A full-rank system alone cannot certify the distance
bound. A regular odd polygon has full rank already from its side lengths.

[Cut.lean](Cut.lean) checks the integer inequality following the geometric
count. It does not formalize the incidence argument or linear algebra.
