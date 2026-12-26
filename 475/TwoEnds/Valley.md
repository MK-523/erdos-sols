# A descending zigzag with a prescribed extra

Let $T\subseteq[1,m]$ be a set of paired integer magnitudes and let $s\in[1,m]\setminus T$ be a single extra positive integer. The goal is to order the steps $\pm T$ and $+s$ so that all vertices, including zero, are distinct in $[-m,m+s]$. We give sufficient conditions, with no restriction on $s$ beyond the input conditions. The empty paired set is immediate.

Write $M=\max T$. Let $W$ traverse the magnitudes of $T$ in strictly decreasing order with alternating signs, starting with $+M$. Denote the vertex set of a word $X$ starting at zero by $V(X)$ and its reversal by $X^*$. Every new landing of $W$ after the first lies strictly inside the preceding edge interval. Thus $W$ is simple in $[0,M]$. Its peaks decrease strictly and its valleys increase strictly, and each peak exceeds every valley.

We use the following observation. If $P,Q$ are simple nonnegative paths ending at the same $d>0$, using the required paired steps in $P,-Q$ together, and their maxima are at most $M+d$ and $M$ respectively, take
$$
 P^*,\quad s,\quad -Q^*.
$$
The two sets of vertices are $d-V(P)$ and $s+V(Q)$. They are within the required bounds and are disjoint if $d<s$, or more generally if $d-s$ is not a sum of a vertex of $P$ and a vertex of $Q$.

## Initial reductions

If $s\notin V(W)$, let $W'$ be the analogous positive-first word omitting $M$. Then $W=(M,-W')$, so $M-s\notin V(W')$. Use
$$
 -M,\quad s,\quad W',\quad M,\quad -(W')^*.
$$
Besides $0,-M$ the two vertex sets are $s-M+V(W')$ and $s+V(W')$. They are disjoint, neither contains zero, and all lie in the required interval since $0\le V(W')<M$ in the pointwise sense.

If $s$ is a peak strictly before the end of $W$, its endpoint $d$ satisfies $d<s$. Use $P=Q=W$.

If $s$ is a valley, let $C$ be the initial segment ending at this valley and $H$ the positive-first descending zigzag on all remaining magnitudes. Thus $W=(C,H)$. For nonempty $H$ with endpoint $t$, the choice $P=Q=W$ works whenever $t\notin V(W)+V(W)$. In particular for $t<s$ one need only test sums of two valley heights of $C$, allowing zero and repetitions. A different test applies if the maximum of $V(H)$ is less than $s$ and every strictly positive $v\in V(H)$ satisfies $s-v\notin V(C)$. Then $P=Q=(C,-H)$ is simple and nonnegative with endpoint $s-t<s$.

## When the last vertex equals the extra

Suppose $W$ ends at $s$. Regardless of the parity of its length, if $M-s\notin V(W)$, the problem is solved. In the order
$$
 W^*,\quad s,\quad -W^*
$$
the two exterior vertex sets are $s-V(W)$ and $s+V(W)$, meeting only at $s$. That repeated value occurs just before the central step and at the final vertex. Interchange the adjacent steps $+M,+s$. This changes only the earlier occurrence, replacing it by $2s-M$. Its distance from $s$ is $M-s$, so it misses the unchanged vertices. The new vertex is within bounds.

For a terminal valley write
$$
 W=(a_1,-b_1,\ldots,a_k,-b_k),\qquad a_1=M>b_1>a_2>b_2>\cdots>a_k>b_k=b .
$$
Define $e_i=a_i-b_i$, so $s=\sum_i e_i$. For $k=1$ the preceding interchange works since $M-s=b\notin\{0,M,s\}$. For general $k$ each of the following tests suffices independently.

**Reorder three central steps.** If $M-b$ and $|M-s-b|$ both miss $V(W)$, replace the central triple $(M,s,b)$ by $(b,s,M)$ in the displayed order. The affected heights change from $s,2s$ to $s+b-M,2s+b-M$. Their distances from $s$ are the two excluded numbers, and they are distinct and within bounds. This removes the earlier occurrence of $s$.

**A large first difference.** For $k>1$ and $e_1\ge s/2$, let $U$ omit the first two steps of $W$. Its endpoint $d=s-e_1$ is positive and less than $s$. Take
$$
 P=(M,U^*,-M),\qquad Q=(b_1,U^*,-b_1).
$$
For either wrapping magnitude $y$ the interior vertices are $y+d-V(U)$, strictly above $d$ since $\max V(U)=a_2<b_1$. The maxima are $M+d$ and $b_1+d\le M$. Apply the observation.

**A strict interior minimum.** If $1<i<k$ and $e_i<\min(e_{i-1},e_{i+1})$, replace $(a_i,-b_i)$ by $(b_i,-a_i)$ in $W$ to obtain $U$. The lower heights between groups are the partial sums of the differences with just $e_i$ negated. The single descent lands strictly above the level before the preceding rise. The next rise passes the previous maximum. Thus the lower heights are distinct and nonnegative with final strict maximum $d=s-2e_i\in(0,s)$.

The upper height of group $j$ with lower endpoints $u,v$ is $b_j+\max(u,v)$. Consecutive groups sharing level $v$ have upper heights respectively at least $b_j+v$ and at most $a_{j+1}+v<b_j+v$. The upper heights decrease from $M$ to $b+d>d$. Hence $U$ is simple in $[0,M]$. Take $P=Q=U$.

**A smallest last difference.** If $k>1$ and $e_k=\min_i e_i$, start at endpoint $d=e_k<s$ with the two smallest paired magnitudes $b_k,a_k$. In the subsequent list of gaps read in increasing magnitude, every two successive gaps include an $e_i$ for $i<k$. Their sum is therefore at least $d$. The theorem in HalfGaps.md applies.

These tests do not prove that every input is covered. In particular the interchange involving $M$ may be blocked by another vertex of the zigzag, and the other tests need not succeed.
