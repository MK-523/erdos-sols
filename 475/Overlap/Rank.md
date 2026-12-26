# A linear sufficient bound in the rank of the zero-sum subsets

Let $m,s$ be positive integers and $U$ a set of $n$ distinct nonzero integers in $[-m-s,m]$ with sum $s$. Write $P,N$ for the sets of positive and negative labels and $p,q$ for their sizes. Put
$$
r=\operatorname{rank}\{\mathbf 1_Z:\ Z\subseteq U,\ \sum Z=0\},\qquad d=r+1.
$$
Any field works, including the two-element field. Only the sum condition defining $Z$ is over the integers. One may compute the rank using just the minimal nonempty zero-sum subsets, since every zero-sum subset partitions into such sets.

**Theorem.** If $n\ge 13d+11$, some ordering of $U$ has distinct heights, including the initial zero, in $[-m,m+s]$. More precisely any of the following conditions suffices.

* Both counts are at least $3d+4$.
* The larger count is at least $4d+2\min(p,q)+2$.

These imply the stated bound because when the smaller count $t$ is at most $3d+3$, we have $4d+3t+2\le13d+11$.

## Three sets of coordinates on a sign

Let $V$ be the span of the zero-set indicators and the constant vector of ones, of dimension at most $d$. For either sign $S$ make the following choices. By a basis of coordinates on a set $T$ we mean a subset of $T$ whose evaluations form a basis of the span of all evaluations on $T$, acting on $V$. Matching on that basis implies matching throughout $T$.

1. Choose a basis $A$ on $S$, then a basis $C$ on $S\setminus A$.
2. Put $R=S\setminus(A\cup C)$ and choose a basis $B$ on $R$. Call the elements of $R$ regular and those of $R\setminus B$ free for placement.
3. Require the subsequence of this sign to have $A$ before $B$ before $C$, with the free labels allowed anywhere.

In any such order a zero-sum interval meets $R$ in either all or none of it. Indeed a mixed indicator on $R$ must be mixed on each of $A,B,C$, by comparison with the constant vectors zero and one. An interval meeting both $A$ and $C$ contains all of $B$, a contradiction.

We use one further choice on a subspace $K\subseteq V$ of vectors vanishing throughout $R$. Choose $X\subseteq A$ as a basis of the evaluations on $S$ restricted to $K$. This works since $A$ spans those evaluations even on $V$. Then $|X|\le\dim K\le d-|B|$. Any zero-set indicator in $K$ meeting this sign must meet $X$.

## Both sign counts at least $3d+4$

Use the choices above for each sign, indexed by $+$ and $-$. Use the **same** $K$ for both, consisting of vectors vanishing on $R_+\cup R_-$. Then
$$
k=\dim K\le d-\max(|B_+|,|B_-|).
$$
Each sign has at least $k+4$ free labels since $|A|+|C|\le 2d$.

For each sign take the queue
$$
X,\quad A\setminus X,\quad B,\quad C
$$
with any internal orders. Insert one free label between $X$ and the rest of the queue. Also require that the first and last labels of each sign are free. A further rule is that two labels of opposite $X$ sets may never be adjacent in the full word. When this would happen, insert a free label of the currently requested sign before its next $X$ instead. For each sign at most $k$ of these insertions are needed, as each uses a different preceding member of the opposite $X$ set.

We let the current height determine which sign to request. At height at most $s$ request a positive, and above $s$ request a negative. This stays in the band. If only one sign remains in the part being ordered, use it to reach the prescribed endpoint monotonically. Use the following endpoint convention.

* If two free negatives have magnitudes at most $m$, place them first and last globally. They are also the first and last negatives required above. With first and last steps $-a,-b$, the interior starts at $-a$ and ends at $s+b$, both legal.
* Otherwise choose a free negative of magnitude greater than $m$ as the first negative. Apply the sign rule to the whole word. The step immediately after this first negative must be positive since the new height is strictly below $s$ and the final height is $s$. Use a free positive here, reserving an extra one for this purpose. Any unused free labels can be placed after their queue before the last label of that sign. In particular, if the positive queue is already finished at this request, the remaining positives are free.

This uses at most $k+4$ free labels per sign before accounting for surplus. One can keep the extra positive available until the first negative, since immediately before that negative some positive must still be available after it. If only surplus and reserved free labels remain on that sign, use them as needed.

Suppose a nonempty zero interval exists. It cannot contain all regular positives since it would then contain all positives, of greater mass than all negative magnitudes together. Hence it misses $R_+$. It cannot contain all regular negatives either. In the first convention it would contain both endpoints, and in the second it would include the positive between the first and last negatives that was required to be regular. Thus it misses both regular sets.

Its indicator lies in $K$. A zero interval must use both signs and hence both $X$ sets. On either sign it can use only $X$ because a regular label separates $X$ from the rest of the queue. This forces an adjacent pair of opposite $X$ labels, which was excluded.

## A sign of size at least $4d+2t+2$ with $t$ labels of the other sign

Work forward from $0$ to $e=s$ if the larger sign is positive. Otherwise negate the steps and work backwards from $s$ to $e=0$, reversing the resulting path at the end. Thus the chosen sign now has positive steps, and in the interval $[e-D,e+H]$ the positive steps are at most $H$ and negative magnitudes at most $D$. Both $D,H$ are at least $m$.

Use $A,B,C,R$ only for the larger sign. Let $K$ be the kernel on $R$ and write $k=|X|\le d-|B|$. There are at least $2k+2t+2$ free labels because
$$
|A|+|C|+|B|+2k\le 4d.
$$
Fix two free labels of magnitude at most $m$ as the first and last steps globally. Such labels exist even in the backward orientation because the original negative mass is below $tm$ in that case. The start and end of the interior path are legal.

Take the $2k$ smallest remaining free labels. Make a positive block of three for each $x\in X$, with $x$ between two of these labels. Let $\beta$ be the largest of the $2k$ labels, or zero for $k=0$. The other free labels, at least $2t$ of them, are available as single steps of size at least $\beta$. Order the positive blocks and singletons from $A,B,C$ in the prescribed order, with the extra free labels available separately. Every queued block has mass at most $H+2\beta$.

While negative steps and queued positive blocks both remain, at height $y$ use the following rules.

* If $y>e$, take any negative.
* If $y\le e-2\beta$, take the next queued block.
* If $e-2\beta<y\le e$, take an extra free positive.

Each step or block fits, including its interior by monotonicity. A visit to the third range uses at most two free positives before $y>e$, when a negative must be taken. Hence $2t$ suffice. If the queue runs out, use the ordinary sign rule on remaining singletons. If one sign runs out, finish monotonically to the prescribed interior endpoint.

A nonempty zero interval containing all of $R$ would be the whole word by the two fixed end steps. Therefore it avoids $R$, so it meets $X$. Each such step is immediately flanked on both sides by regular labels. The interval must be a singleton, impossible. This proves the theorem.
