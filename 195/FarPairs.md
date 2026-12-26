# Arbitrary first-block orders with binary continuations

Suppose a residue class has never been visited. Use integer coordinates in this class, starting at $0$ on the ray visited first. The other ray has negative coordinates. Let $S$ consist of the entries of that first block in the class. Allow **any order of these entries** and arbitrary holes in $S$.

**Theorem.** Suppose $[0,31]\subseteq S\subseteq[0,n]$. If the next blocks on the two rays order the unused points in $[0,3n]$ and $[-2n,-1]$ by opposite binary preferences, the enumeration contains a four-term progression. Either ray can be visited next, and the two blocks can even be interleaved.

In fact, at each binary node we only need to compare the following pairs $x,y$ of unused points from different children.

* If $0<x$, $4x<3y$, $2y\le3x$, and $y\le3n$, the preferred child coming first as $x$ requires $x$ before $y$.
* If $-2n\le y\le2x<0$, the other child coming first as $x$ requires $x$ before $y$.

These are one-way requirements. The comparison is unrestricted when $x$ belongs to the opposite child from the one specified.

The bound 32 is sufficient. Sharpness is open for this model. The [nine-point bound](Binary.md) relies on a stronger condition on the first block.

## A condition independent of the first-block order

Write $a\prec b$ for the binary preference on the first ray. Suppose $a,b\in S$, $a\prec b$, $2a<b$. If $b$ occurred before $a$, then $2a-b,3a-2b$ would be unused negative points satisfying the second comparison rule, in the other child and the preferred child respectively. They would complete an ordered progression. Hence $a$ occurs before $b$. Now $2b-a,3b-2a$ satisfy the first rule, in the preferred child and the other child. Therefore
$$
 a,b\in S,\quad a\prec b,\quad 2a<b
 \quad\Longrightarrow\quad 2b-a\in S\text{ or }3b-2a\in S. \tag{1}
$$

Condition (1) passes to each normalized parity child $z\mapsto 2z+r$ with $r=0,1$, since $b>2a$ implies $2b+r>2(2a+r)$. It need not pass to arbitrary translations. This is why the proof below keeps two intervals.

## The descent

Consider any bounded set $S$ of nonnegative integers satisfying (1). Write $X,Y$ for its preferred and disfavored parities, and $F,D$ for the preferred and disfavored children within $Y$. All values below are in the original coordinates. At any node, the maximum $M$ of its disfavored child **reflects** every $i$ in the preferred child with $2i<M$. Indeed $3M-2i$ would have to lie in the disfavored child above $M$, so $2M-i$ lies in the preferred child.

Suppose $S$ contains $[h,h+31]$ with $h\ge0$ and that $B=\max D\ge2h+41$. Let $i_0$ and $x_0$ be the first values in this interval in $F$ and $X$, respectively. For
$$i=i_0+4k,\quad 0\le k\le4,\qquad x=x_0+2j,\quad 0\le j\le15,$$
we have $i\le h+19$ and $x\le h+31$. Reflection gives $t=2B-i\in F$ and $t>2x$. Apply (1) to $x,t$. The alternative $3t-2x$ belongs to the residue of $D$ modulo four and exceeds $B$. Hence
$$
  2t-x=4B-2i_0-x_0-2(4k+j)\in X.
$$
As $4k+j$ runs through $[0,31]$, this gives 32 consecutive points of $X$ in its own coordinates. In the normalized child the old points $x_0+2j$ give $[l',l'+15]$ and the new points give $[h',h'+31]$. Their starts obey $h'\ge2l'+15$, since $x_0\le h+1$ and the smallest new point is at least $5h+95$ before normalization.

It remains to ensure a sufficiently large $B$ each time.

* Initially $S$ contains $[0,31]$. In the disfavored child of $D$ modulo eight the maximum is at least 24. Reflect a point at most 7 in its preferred sibling to obtain $B\ge48-7=41$.
* Subsequently $S$ contains $[l,l+15]$ and $[h,h+31]$ with $h\ge2l+15$ and $l\ge0$. Follow disfavored children to moduli eight and sixteen. The last such child has maximum $A\ge h+16$. Its preferred sibling contains a point at most $l+15$, with $2(l+15)<A$. Reflect it to see that the disfavored child modulo eight has maximum $C\ge2h-l+17$. Its preferred sibling contains a point at most $l+7$. Another reflection gives
$$B\ge 2C-l-7\ge4h-3l+27\ge2h+41.$$

Thus descent to the normalized preferred parity can repeat indefinitely. It strictly decreases the maximum of a bounded set with such intervals, a contradiction.

[FarPairs.lean](FarPairs.lean) verifies the complete implication through the theorem `arbitrary_seed` with Lean 4.33.1 and the standard library. The two-interval argument is `no_two_intervals` and the bound for (1) is `no_thirty_two`. The result concerns only the stated continuation rules, which an unrestricted enumeration need not follow.
