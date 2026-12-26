# Pairwise disjoint minimal zero-sum subsets

Let $U$ consist of distinct nonzero integers in $[-m-s,m]$, of total $s>0$, with $m\ge1$. Call a nonempty zero-sum subset minimal if none of its nonempty proper subsets sums to zero.

**Theorem.** If the minimal zero-sum subsets are pairwise disjoint, there is a permutation with all vertices including zero distinct in $[-m,m+s]$. There is no lower bound on $n$ relative to the zero-sum subset sizes.

[The Lean proof](Formal/Disjoint.lean) starts with the pairwise-disjointness hypothesis and constructs the decomposition. [Replay instructions](Formal/) are included.

Every nonempty zero-sum set is a union of minimal ones. Indeed, remove an inclusion-minimal nonempty zero-sum subset and repeat on the zero-sum remainder until it is empty. Enumerate the minimal sets as $C_1,\ldots,C_r$ and put
$$
 T=U\setminus\bigcup_i C_i .
$$
Since the cycles are disjoint, $T$ has total $s$ and is nonempty. No zero-sum subset meets $T$.

For every $i$, choose a positive label $a_i\in C_i$. Put either $\{a_i\}$ or $C_i\setminus\{a_i\}$ into the right part $R$, putting the complementary portion into $L$. These contribute respectively $a_i$ or $-a_i$ to the sum of $R$. Choose the contribution with sign opposite to the running sum, breaking a tie arbitrarily. Since $a_i\le m$, the final sum $w$ of $R$ belongs to $[-m,m]$.

Now order the three parts $L,T,R$ consecutively. Their boundary heights are
$$
 0,\quad -w,\quad s-w,\quad s .
$$
All are in the band. Within each part take a positive step at heights at most $s$ and a negative step above $s$. Each such step fits. If the desired sign runs out, proceed monotonically to the legal endpoint of the part.

Any nonempty zero interval would contain a whole $C_i$. That cycle has labels in both $L$ and $R$, so the interval would contain $T$, impossible. This proves the result, including the case of no cycles.

For example take both signs of $2,4,\ldots,2^k$ and the single extra $1$, with $m=2^k$. The extra belongs to no zero set by parity. The largest magnitude used on just one side of a proposed relation would exceed the sum of all smaller distinct magnitudes, so the minimal cycles are exactly the opposite pairs. Here $s=1$, the largest zero-sum subset has size $n-1$, and the possible nonempty sizes are all the even numbers up to $n-1$.

## A criterion allowing overlaps

Take any nonempty $T$ of labels belonging to no zero-sum subset, and let $v$ be its sum. Split $U\setminus T$ into parts $A_i$ so every minimal zero-sum subset lies within some one part. Suppose each $A_i$ has a partition into two zero-sum-free sets $B_i,D_i$ such that
$$
 \left|\sum B_i-\sum D_i\right|\le 2m+s-|v|,\qquad |v|\le 2m+s .
$$
Then the same conclusion holds. In particular one can use the positive and negative labels of each part when its total absolute mass is at most $2m+s-|v|$.

Assign one set in each partition to $L$ and the other to $R$, orienting them so the running difference of their sums stays in $[-(2m+s-|v|),2m+s-|v|]$. With $l=\sum L$, $r=\sum R$ we have $l+r=s-v$, and thus
$$
 |2l-s|,\, |2r-s|\ \le\ |v|+|l-r|\ \le\ 2m+s .
$$
Both $l,r$ are in the band. Therefore the boundary heights $0,l,s-r,s$ are legal, since reflection about $s/2$ preserves the band. No minimal cycle is monochromatic, so again a zero interval would have to cross $T$.

## Checks

[Disjoint.py](Disjoint.py) examines every subset of the nonzero integers between $-8$ and $8$ with positive sum, using the smallest feasible $m$ in each case. It identifies inclusion-minimal zero-sum subsets by iterating masks in increasing order, which visits proper subsets first. It checks the disjoint construction whenever applicable, and otherwise tries the overlap criterion using connected components of intersecting cycles, a sign split and all inactive labels in $T$. It verifies the returned permutation, endpoint, bounds and all vertex inequalities.

The [replay](disjoint.log) checked 4,035 paths in the disjoint branch and 2,052 in the overlapping branch. The enumeration tests the implementations. The proof above has no finite-box assumption.
