# An upper bound below 0.47 for the limiting density

For each valid increasing list in $[1,n]$ of length $k$,
$$
 k\le\frac{27067}{57600}n+\sqrt{2n}+28.
$$
Here is the reduction to the finite computations. It uses the graph in FullCross.md, the final comparison in Speed.md, and the new scan in Review.md. Lean proves the reduction in Funding.lean, Prices.lean and Bound.lean. The finite local searches and their representation of actual lists have separate mathematical and computational checks.

## The prices

Write $S_0=0$ and $S_j=\sum_{i=1}^j a_i$. Give every integer $x$ in $(n/2,n]$ twelve units. Mark all singles and all adjacent sums of two entries both in $(n/3,n/2]$. Each unmarked integer is a vacancy. As in FullCross.md, separate vacancies into $H,M,U$ in
$$
 (n/2,2n/3],\quad (2n/3,3n/4],\quad (3n/4,n].
$$
The ticks of $H,U$ are $3x,2x$ respectively. The selected events are the consecutive pairs and triples of entries in $(n/4,n/3]$. They alternate. Let
$$
 A=(3n/2,27n/16],\quad B=(27n/16,9n/5],\quad F=A\cup B,
$$
$$
 W_0=(9n/5,243n/128],\qquad W_1=(243n/128,2n].
$$
All these are intervals of ticks.

The raw price of a mark is zero. Every vacancy costs six, with two additions. An unselected $H$ in $F$ has price twelve and an unselected $H$ in $W_0$ has price eight. In the **final price** reduce six to four on each $U$ in $A$ that is not the sum of any three consecutive terms. All other prices remain as before. The credit at an integer is twelve minus its final price. Write $P$ for total final price.

The two-unit increase in the first part of $W$ is feasible because the corresponding three-term suffix has a four-term extension in $A$. The two-unit reduction on the latter restores the credit. This relation determines the split at $243n/128$.

## Funding directly from the valid list

Ignore the $u$ endpoints with $S_j\le n$, and the first term exceeding each of the two thresholds $n/4,n/3$, if present. We have $u(u+1)\le 2n$. Every other endpoint receives at least twelve units of credit from its own suffix sums in $(n/2,n]$.

For $a_j>n/2$ use the endpoint itself. If $n/3<a_j\le n/2$, its preceding term also exceeds $n/3$, so the pair is marked. Now let $a_j\le n/3$. Let $x$ be the sum of the longest suffix ending there of sum at most $n$, let $r$ be its length, and let $y$ be the sum after omitting its first term. Then $r\ge3$. The preceding term exists and adjoining it would exceed $n$. Strict increase gives
$$
 x>\frac{r}{r+1}n,\qquad y>\frac{r-1}{r+1}n.
$$
In particular $x>3n/4$ and $y>n/2$.

- For $r=3$ the last entry exceeds $n/4$, since the last four would otherwise fit. Our boundary exclusion gives that the preceding entry exceeds $n/4$ too. Thus $y$ is a selected pair and has credit at least six. The credit at $x$ is also at least six.
- For $r\ge5$ we have $y>2n/3$, giving at least six units at both integers.
- For $r=4$ we have $y>3n/5$. If $y>81n/128$, both credits are at least six. Otherwise
$$
 4n/5<x<4y/3\le27n/32.
$$
The middle inequality uses strict increase. The tick of $x$ is in $A$, and a four-term sum cannot be equal to any three-term sum. Thus $x$ has credit at least eight, while $y$ has credit at least four.

Distinctness guarantees that no integer supports two different suffixes. This pays for all but at most $u+2$ endpoints. Since $12\lceil n/2\rceil\le6n+6$,
$$
 12k+P\le 6n+12u+30. \tag{1}
$$
This inequality is unconditional and is proved by Joint357.capacity.

## Combining the price bounds

Let $F_*,B_*$ be raw totals on $F,B$. Let $H_*$ count vacancies in $(n/2,9n/16]$. These are precisely the $H$ vacancies in $A$. For each selected pair in $A$ other than possibly the first pair of its band, prepend the preceding term from that band. This gives a triple whose tick is earlier, still in $A$. It is unmarked by validity. All such triples are different and retain price six. An unselected $H$ costs twelve. Therefore the number of triples with unreduced price in $A$ is at least the number of selected $H$ there minus one.

Writing $Z$ for the count of reduced-price events gives $F_*-B_*\ge12H_*-6+6Z$. If $V$ is the raw total on $W_0,W_1$ and the middle vacancies, it follows that
$$
 P=F_*+V-2Z\ge \tfrac23 F_*+\tfrac13 B_*+4H_*+V-2. \tag{2}
$$
Joint357.alternate and Joint357.balance prove this directly. The proof needs only the injection just given.

Here are the external inputs in Joint357.Scan.

1. ExactF.cpp and the first part of Section 5 in FullCross.md give $15F_*\ge11|F|-1324$ and $15B_*\ge11|B|-1324$, where lengths count integer ticks. This gives $F_*\ge 11n/50-89$, $B_*\ge33n/400-89$.
2. Joint.cpp with Middle.py gives the prices $W_0^*,W_1^*$ including each assigned middle vacancy exactly once. Review.md justifies
$$
 100W_0^*\ge65|W_0|-8390,\qquad 100W_1^*\ge57|W_1|-9518.
$$
We allow the potential floor zero here. The sum is at least $39n/320-180$. For $R$ free middle vacancies, $V=W_0^*+W_1^*+6R$.
3. Bonus.cpp with the argument in Triad.md and Speed.md gives $4H_*+6R\ge26n/400-31$. It applies to the disjoint assignments from the two scans.

Substituting in (2) gives $P\ge1733n/4800-302$. By (1),
$$
 12k\le (6-1733/4800)n+12u+332.
$$
Since $u\le\sqrt{2n}$, this proves the claimed result. Joint357.bound checks the equivalent natural-number inequality with truncated subtraction.

The refined lower-order analysis in Localized.md concerns an earlier price system. This proof uses the displayed square-root term and makes no claim to preserve that refinement.
