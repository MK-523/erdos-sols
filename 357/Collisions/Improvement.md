# A collision bound above density 0.557753

This is a written proof. It is independent of the finite scans. The density threshold below is positive, so this does not settle the arbitrary positive-density question.

Let $1\le a_1<\cdots<a_m\le n$ be integers, let $S_0=0$ and $S_j=\sum_{i=1}^j a_i$, and let $r(v)$ count representations of $v$ as a nonempty consecutive sum. Define
$$
 T=\sum_{v>0}r(v)(r(v)-1),\qquad J=\lceil\log_{4/3} n\rceil.
$$
Thus $T$ counts **ordered** pairs of different blocks with the same sum. For every $n\ge1$,
$$
 \boxed{\quad m\le \left(\frac{2}{\sqrt3}-\frac23\right)n
          +\frac{T}{4}+\sqrt{2n}+3J+11.\quad}                 \tag{1}
$$
Consequently, if $T\le(m+1)/2$, then
$$
 m\le \frac{16}{7}\left(\frac1{\sqrt3}-\frac13\right)n
       +\frac87\big(\sqrt{2n}+3J+11\big)+\frac17.            \tag{2}
$$
The leading coefficient is approximately $0.557752996243$. In particular $T>(m+1)/2$ for every fixed density strictly above this coefficient once $n$ is sufficiently large.

## 1. Charge collisions at their last endpoint

Write $(i,j]$ for the block of terms with indices $i+1,\ldots,j$. If two different blocks have equal sum, order their ends $j<l$. Write the equality as
$$
 S_j-S_i=S_l-S_k.
$$
Necessarily $i<k$, by strict increase of the marks. When $j\ne k$, the companion equality is
$$
 S_k-S_i=S_l-S_j.
$$
Both blocks in the companion are nonempty. The companion is different, has the same largest endpoint $l$, and applying the operation again returns the first pair. Each two-element class of unordered equalities contributes exactly one unit to $T/4$. When $j=k$ the blocks are adjacent, and the single unordered equality contributes half a unit. Classes at different largest endpoints cannot intersect.

Let
$$
 I=(n/2,2n/3],\qquad h=\#\{x\in I\cap\mathbb Z:x\notin\{a_1,\ldots,a_m\}\}.
$$
We will prove a budget with a reserve for extra equalities. Suppose $C$ distinct unordered equalities are specified in advance, with the following properties.

* Both blocks consist entirely of terms in $I$ and each has length at least two.
* The blocks are disjoint with at least one intervening term.
* All these equalities have different largest endpoints.

Then
$$
 m+h+C\le \lceil n/2\rceil+T/4+\sqrt{2n}+10.               \tag{3}
$$

For every endpoint $l$, let $b_l$ be the largest number of final terms ending at $l$ with sum at most $n$. This is positive since $a_l\le n$. Ignore endpoints with $S_l\le n$ for now. There are at most $\sqrt{2n}$ of them by $S_l\ge l(l+1)/2$.

For a remaining endpoint put $b=b_l$. Its last $b+1$ terms exist and sum to more than $n$. The average of any final $d$ of them, $1\le d\le b$, is larger than the average of all $b+1$ terms. Hence the sum of the final $d$ exceeds $dn/(b+1)$. Offer the following values at $l$.

* Always offer the sum of the last $b$ terms.
* If $b\ge5$, also offer the sum of the last $b-1$ terms.

All offers lie in $(n/2,n]$. The only offers in $I$ are actual single terms, since $b/(b+1)\ge2/3$ for $b\ge2$ and $(b-1)/(b+1)\ge2/3$ for $b\ge5$. Thus at most $\lceil n/2\rceil-h$ different integers can be offered.

Process endpoints in increasing order. If one of the offers has never been offered before, charge one such integer to this endpoint. Otherwise, if any offer has an earlier nonadjacent matching offer, charge the whole companion class of that equality to this endpoint. If neither rule applies and there are two offers, both have earlier adjacent matches. They are distinct equalities and give two half units. These charges do not overlap, since each new value is charged only once and each equality is charged at its largest endpoint.

An exception is possible only for $b\in\{1,2,3,4\}$ when a matching earlier block ends at $l-b$. That block must be longer than $b$, since it uses smaller terms and has the same sum. In particular $b_{l-b}>b$. Whenever $b_i>b$ and $b+1\le j\le i$, the final $b+1$ terms at $j$ sum to at most the final $b+1$ terms at $i$, so $b_j>b$. It follows that two exceptional endpoints with the same $b$ differ by less than $b$ (every processed endpoint with $b_l=b$ satisfies $l\ge b+1$). There are at most $1+2+3+4=10$ exceptions.

Finally, at the largest endpoint $l$ of any of the specified $C$ equalities the final two terms exceed $n/2$ each, so $b_l=1$. Any collision charge at $l$ made above would have a singleton at $l$ in its class. The specified equality and its companion both have blocks of length at least two at $l$, since taking the companion of disjoint separated blocks extends the later block backwards. Their class is therefore still available. The $C$ reserved classes give another $C$ units of $T/4$. This proves (3).

## 2. A family of forced equalities in two disjoint intervals

Let $(A,B]\subseteq I$ with real $0<A<B$. Choose an odd integer $q\ge3$, put $r=(q+1)/q$, and suppose
$$
 r<B/A\le r^2.
$$
Use the lower and upper intervals
$$
 P=(A,B/r],\qquad Q=(Ar,B].
$$
These are disjoint. Write $h_P,h_Q$ for their respective counts of missing integers. We will obtain a family of $C_{A,B}$ equalities satisfying the three conditions of (3), with blocks supported on $P,Q$, such that
$$
 h_P+h_Q+C_{A,B}\ge \frac B{q+1}-\frac Aq-3.               \tag{4}
$$

Consider all integers $t$ with
$$
 A/q<t\le B/(q+1)-1.
$$
There are at least $B/(q+1)-A/q-2$ such integers. The standard candidates use these two integer intervals, inclusive of both endpoints,
$$
 P_t=[qt,qt+q],\qquad Q_t=[(q+1)t+1,(q+1)t+q].
$$
They lie in $P,Q$ respectively. The first has $q+1$ terms, the second has $q$, and both sums are $q(q+1)(t+1/2)$. If every listed term is present, both are consecutive blocks of the given list.

The lower windows for successive $t$ share one endpoint. We now show how to lose at most **one candidate per missing integer**, despite that overlap.

Call a standard candidate damaged below if any integer of $P_t$ is missing. Make a graph on the damaged indices by joining $t-1$ to $t$ whenever both belong to the candidate range and their common endpoint $qt$ is missing. Each component is an interval of indices. A component of size $s$ has $s-1$ shared missing endpoints. If it has any other missing integer in its lower windows, it accounts for at least $s$ holes. No missing integer belongs to two components, since that would give an edge between them.

For every component having exactly $s-1$ holes, $s\ge2$, pick any of its edges, say the one at $qt$. Replace one lost candidate by the following pair of sets of integers:
$$
 \begin{aligned}
 P'_t&=[qt-(q+1)/2,qt+(q+1)/2]\setminus\{qt\},\\
 Q'_t&=[(q+1)t-(q-1)/2,(q+1)t+(q-1)/2].
 \end{aligned}
$$
The endpoints here are integers since $q$ is odd. Every listed lower term is present because the only holes in the component are shared endpoints spaced $q$ apart, and $(q+1)/2<q$. The lower block is consecutive in the actual list, since the single omitted integer $qt$ is absent. It lies within $P_{t-1}\cup P_t$. Both new sums equal $q(q+1)t$, and the upper window lies in the interval spanned by $Q_{t-1}$ and $Q_t$.

Retain the undamaged standard candidates and these replacements. The preceding count by components shows a loss of at most $h_P$ candidates. All retained upper windows are pairwise disjoint. Indeed the standard upper windows were already disjoint, and each replacement uses only the span of the two upper windows at its edge, both discarded. Different replaced components use disjoint spans. Consequently at most $h_Q$ further candidates fail because of an upper hole.

Each surviving pair consists of two disjoint blocks. Their largest endpoints are distinct, by disjointness of the upper windows. At most one pair is adjacent in the given list, since the first term of its upper block must be the least present term of $Q$. Remove this pair if necessary. This proves (4).

## 3. Fit disjoint families inside the whole interval

Start at $(A_0,B_0]=(n/2,2n/3]$. At stage $i$ write $A=A_i$, $B=B_i$, and $s=A/(B-A)\ge3$. Take the largest odd integer $q\le2s$. Then $q>2s-2\ge4s/3$. For $r=1+1/q$ we have
$$
 r<1+1/s=B/A<r^2.
$$
Use the two intervals of Section 2 and continue on the remaining interval
$$
 (A_{i+1},B_{i+1}]=(B/r,Ar].
$$
The product of the two endpoints stays $n^2/3$. The ratio of the new width to the old width is
$$
 \frac{2s/q+s/q^2-1}{r}
 < \frac32+\frac3{16}-1=\frac{11}{16}<\frac34.
$$
In particular $s$ stays at least three. The different stages use disjoint intervals of integer values. All holes charged are distinct, and the retained equalities have distinct largest endpoints across stages. The main terms of (4) telescope because
$$
 \frac B{q+1}-\frac Aq=(A+B)-(B/r+Ar).
$$
After $J$ stages the remaining width is at most $1/6$, and its endpoints straddle $n/\sqrt3$. Hence their sum is at most $2n/\sqrt3+1/6$. Summing (4) gives
$$
 h+C\ge\left(\frac76-\frac2{\sqrt3}\right)n-3J-\frac16.
$$
Combining with (3) and $\lceil n/2\rceil\le n/2+1/2$ proves (1). Substituting $T\le(m+1)/2$ proves (2).

## A two-stage rational version

The first stage uses $q=5$ and leaves $(5n/9,3n/5]$. The second uses $q=25$. The two gains in (4), before the constant deductions, are $n/90$ and $n/1170$. Their sum is $7n/585$. Therefore
$$
 m\le \left(\frac12-\frac7{585}\right)n+T/4+\sqrt{2n}+17,
$$
and when $T\le(m+1)/2$,
$$
 m\le\frac{2284}{4095}n+\frac87\left(\sqrt{2n}+17\right)+\frac17.
$$
This version requires no choice of a growing number of stages. The first stage alone yields leading coefficient $176/315$ under the same collision assumption.
