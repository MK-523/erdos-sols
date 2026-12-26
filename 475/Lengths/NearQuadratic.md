# A near-quadratic sufficient bound for prescribed lengths

Let $m,s\ge1$ be integers. Let $U$ consist of $n$ distinct nonzero integers in $[-m-s,m]$ of sum $s$. Fix any set $\mathcal L\subseteq[1,n]$ of at most $t$ lengths, where $t\ge1$ is an integer.

**Theorem.** For an absolute constant $C$, if
$$
 n\ \ge\ (t+2)^2 \exp\big(C\sqrt{\log(t+2)}\big),
$$
there is a permutation of $U$ with all vertices $v_0=0,v_1,\ldots,v_n=s$ in $[-m,m+s]$ and $v_i\ne v_j$ whenever $j-i\in\mathcal L$.

In particular $O_\varepsilon(t^{2+\varepsilon})$ steps suffice for each fixed $\varepsilon>0$. If $t$ bounds the number of different cardinalities of nonempty zero-sum subsets, these conclusions give **full** distinctness. The proof gives no such conclusion when this number is comparable to $n$. The constant in the asymptotic bound is not optimized. [Lengths.md](Lengths.md) gives a separate explicit degree-9 bound by a simpler argument.

## 1. Parameters and orientation

We use Sections 2–3 of [Lengths.md](Lengths.md), [Balance.md](Balance.md) and the weighted lemma in [Local.md](Local.md). Write
$$
 H=32(t+1),\quad r=\max(3,\lceil\sqrt{\log(t+2)}\rceil),\quad B=10r+12,\quad D=1024tH.
$$
Use a reserve of
$$
 h=\lceil (t+2)^2\exp(Kr)\rceil
$$
labels, where $K$ is a sufficiently large absolute constant chosen before $C$. Put
$$
 W=100(r+B+1),\qquad \lambda=4\sqrt h\log h.
$$
The following estimates explain all choices of constants.

* $h^{r-1}\ge (B 2^{4B+r+5}D)^r$. Indeed $\log D=O(r^2)$ and $\log(B 2^{4B+r+5})=O(r)$.
* $(2B+1)2^{r+4}(tH+(t+H)\lambda)/h$ can be made arbitrarily small uniformly in $t$ by increasing $K$. After division by $\sqrt h$ the factor $t+H$ contributes $O(\exp(-Kr/2))$, and $\log h=O(r^2+Kr)$. This absorbs every absolute factor implicit below, including those in the density requirement of Balance.md.
* By increasing $C$, the size $n$ exceeds any fixed constant times $h\log(2h)(W\log(2H))^2$, as well as the small-step threshold in Lengths.md.

If one sign has at least $H$ magnitudes at most $m/H$, apply Section 3 of Lengths.md. Henceforth each sign has fewer than $H$ such steps.

We either walk forward from zero to $e=s$ or walk backward from $s$ to $e=0$ using negated steps. Reversing the second traversal at the end preserves every distance. The band is unchanged. From a height in it any oriented positive fits at height at most $e$, and any oriented negative fits above $e$.

Partition $(m/H,2m]$ by dyadic ranges $(u,2u]$ descending from $2m$, each subdivided into $W$ equal intervals. There are $O(W\log(2H))$ intervals. For any chosen pool of at least a sufficiently large constant times $h\log(2h)W\log(2H)$ oriented positives of size at most $2m$, disregard those at most $m/H$. Some interval contains at least $10h\lceil\log(2h)\rceil$ remaining labels. Select $h$ as $R$ by the final part of Balance.md. Put
$$
 a=\min R>m/H,\qquad \Delta=\max R-a\le a/W,\qquad \bar a=h^{-1}\sum R .
$$
The entire interval used in this selection has width at most $a/W$.

Let $p,q_0$ denote the original positive and negative counts. We choose the orientation and the pool as follows.

* If $q_0>p$, walk backward. Use the smallest $\lfloor q_0/2\rfloor$ original negative magnitudes as the pool. They are at most $2m$ since the original negative mass is less than $pm$. The total original negative mass is at least $q_0a/2$, since the upper half are at least $a$. The original positives of size at least $a/4$ thus have total at least $q_0a/4$.
* If $p\ge q_0$, take a most populated subdivision interval for original positives above $m/H$. Say it contains $L$ labels and the smallest of them is $A$. All $L$ lie in $[A,2A]$. If at least $L/20$ original negatives have magnitude below $A/2$, walk backward using these magnitudes as the pool. There are enough by the squared factor in the size condition, and the original positives of size at least $a/4$ have mass at least $LA$.
* Otherwise walk forward, selecting $R$ from the $L$ labels in the indicated interval. Here $A\le a\le2A$ and fewer than $L/20$ negative magnitudes are below $a/4$.

Call an oriented negative **small** for the rest of this proof if its magnitude is below $a/4$. In either backward case the total mass of the oriented negatives which are not small exceeds $10ha$. This follows from the bounds just proved since $q_0$ in the first case or $L$ in the second exceeds $100h$.

## 2. Starting the walk and protecting the last vertices

The later construction takes a positive when the height is at most $e$, and a negative otherwise. Call this rule the sweep. As long as steps remain, the required sign exists by the fixed endpoint. The last positive will belong to $R$, so the vertices from its landing onward are
$$
 e+\text{sum of the magnitudes of the last }j\text{ negatives},\quad
 \text{at rank }n-j,
$$
with that sum at most $2m$. Any consecutive run of negatives of total magnitude at most $2m$ has at most $3H$ members, since fewer than $H$ are at most $m/H$. We call all such possible terminal heights at their indicated ranks the final list. We arrange for this list to be known in advance. While fixing the early walk, avoid both earlier heights and this list at distances in $\mathcal L$. Each proposed new rank has at most $2t$ exclusions. All the listed ranks are strictly later during this construction because all $h$ reserved positives remain.

We need an additional property when we finish the early walk. At most $4t$ small negatives should remain by then. This ensures that the one-position tests in Section 5 have low degree. Put $c=2t(3H+2)$.

### Forward preparation

Let $P_c$ be the total of the largest $c$ original positives. If the mass of the negatives which are not small is at least $P_c+2ha$, sort all negatives by increasing magnitude. No preliminary steps are needed. At the end of the early walk the remaining positive mass is at most $P_c+2ha$, and the height is at most $s$. Thus the remaining negative mass is at most that much and no small negative remains, by the sorted order.

Otherwise the total $s$ satisfies
$$
 s>(L-c)A-2ha-(L/20)(A/2)>LA/2
$$
since $L>100h$ and $c<h$. Here the original positive mass is at least $P_c+(L-c)A$. For each small negative $-b$ use a separate triple $x,-b,y$ with $x,y$ distinct unused labels from the $L$ outside $R$. Both exceed $b$, so its two interior vertices are distinct and strictly between its endpoints. The triples rise by less than $4A$ each and together end below $s$. They form a simple preliminary path. Sort all remaining negatives by increasing magnitude. In both forward cases all vertices constructed so far lie below the final list, which starts at $s$.

### Backward preparation

All oriented negatives have magnitude at most $m$. Set aside the largest $4H+10$ to use last among negatives, in increasing order of magnitude. There are more than this many which are not small, by their mass and $a>m/H$. If $s\le2m$ and a suffix of the list has total magnitude $s$, interchange the two adjacent entries straddling its boundary. Such a suffix has length at most $3H$. This changes just that suffix sum, so the initial $s$ avoids the final list.

Fix the order of the unreserved positives above $a/4$, putting those above $2m$ first. Start at height $s>0$. While above zero with more than $4t$ small negatives available, take a small negative. If its landing is nonpositive and there is a positive on the fixed list, take that next positive immediately. Its landing will be positive, since the negative had magnitude less than $a/4$. When choosing the negative, check it and the possible next positive against the past and the final list. At most $4t$ choices are excluded, since both heights are fixed translates of the candidate and unequal to one another.

If the phase ends above zero there are at most $4t$ small negatives left. Continue taking negatives from outside the set-aside list while above zero, following a nonpositive landing with the next positive above $2m$ whenever one remains. That positive lands above $m$. Before every such negative choice the remaining negative mass is at least $ha-m$ by the endpoint and untouched reserve. More than $h/H-1$ negatives remain. Excluding the set-aside list still leaves more than $4t$ choices, so the same tests work. The procedure stops at a nonpositive height with all positives above $2m$ used.

Sort all unused negatives by increasing magnitude, retaining the possible adjacent interchange at the end. If the first phase ended at a nonpositive height, all unreserved positives above $a/4$ were exhausted, and the negatives which are not small are untouched. At the end of the early walk the remaining positive mass is then at most $2ha+ca/4$, below the mass $10ha$ guaranteed for the negatives which were not small. The remaining negative mass is at most the remaining positive mass since the height is nonpositive. The sorted order therefore leaves no small negatives in this case either.

### The early sweep

In both orientations write $z\le e$ for the starting height of the remaining sweep, $b_1,\ldots,b_q$ for the fixed remaining negative magnitudes and $Y_j=\sum_{i\le j}b_i$, $Y_0=0$. All positives in the sweep are at most $2m$. Let $X_u$ be the sum of its first $u$ positives. Negative number $j$ occurs after the least $u$ with
$$
 X_u>T_j,\qquad T_j=e-z+Y_{j-1}.
$$
This follows by processing each batch of crossed thresholds before the next positive. In an interval of length $L$ there are at most $H+1+LH/m$ thresholds, by counting the gaps larger than $m/H$. Thus any positive triggers at most $3H+1$ negatives.

As long as there are more than $c$ unreserved positives, choose one and process its entire batch of negatives. Each of at most $3H+2$ landings is a fixed translate of the candidate, as the negative order is fixed. They are distinct among themselves and at most $c$ candidates fail the comparisons with earlier heights and the final list. This completes the early walk at a height at most $e$. Every vertex of this walk is fixed, including the initial zero in the forward case or the initial $s$ in the backward case.

## 3. Fixing the slots of the exceptions

Call a reserved order admissible if each of its prefix sums of $i$ labels differs from $i\bar a$ by at most $\lambda a$. Put $X^0_u$ for the positive sum through $u$ with every reserved entry replaced by $\bar a$. Then $|X_u-X^0_u|\le\lambda a$ for admissible orders. We will obtain one at the end.

The remaining unreserved positives are the exceptions. Insert them in decreasing order in the list of $h$ reserved slots, using at least two reserved entries before the first and between exceptions. Finish inserting before the halfway point. We require that for any admissible order there be no zero block in the later walk at a prescribed length using no reserved step. Such a block would have exactly one positive, an exception $f$. In the backward case no negative in it can be from the set-aside list. Indeed even when leaving only $\lfloor h/2\rfloor$ reserved positives after $f$, their mass is greater than $(4H+11)m$. If the set-aside list had been reached by the end of the batch of $f$, the remaining negative mass would be at most $(4H+10)m$, impossible since the height is at least $-m$ and the endpoint is zero.

For length $\ell\in\mathcal L$, $\ell\ge2$, there is at most one consecutive group of $\ell-1$ negatives of total magnitude $f$ in the strictly increasing part in question. Its first threshold $T_j$ must be crossed by $f$ or by the preceding positive. Hence, writing $X^0$ for the reference positive sum just before $f$, exclude a slot whenever
$$
 |T_j-X^0|\le 2m+\lambda a .
$$
For each exception take the first unexcluded slot respecting the spacing. For fixed $\ell$, along all the examined slots having such a group, $T_j$ is nonincreasing because the exceptions decrease and the group sums strictly increase with the starting index. Meanwhile $X^0$ increases by at least $a$ at every new slot examined. Thus at most $4H+2\lambda+1$ slots in the entire procedure need be skipped for this length. Counting the two steps of spacing for each exception, at most
$$
 2c+t(4H+2\lambda+1)<h/2
$$
reserved entries are needed before the final exception. The same bound applied up to the first hypothetical exhaustion of the first half proves there is always room.

The later walk starts with a reserved positive. Every interval extending from a vertex of the early walk into the later walk uses a reserved label. Every comparison using all $h$ reserved labels starts in the early walk and ends on the final list. These are already safe. Comparisons entirely in the final descent are safe by monotonicity.

## 4. Counting local comparisons for the permutation lemma

A vertex in the sweep with $u$ positives and $j$ negatives used has height $z+X_u-Y_j$ and rank $u+j$ plus the fixed preliminary length. Put $i(u)$ equal to the number of reserved positives among these $u$ positives. This count is fixed by the slots. A vertex is thus a fixed constant plus the sum of the first $i(u)$ reserved entries. Preliminary vertices are fixed and have reserved count zero. When counting possible vertices across orders we count these formulas indexed by $(u,j)$, or fixed preliminary ranks. The numerical height represented by one formula may vary with the order.

Each pair of vertices at a prescribed distance forbids one sum on the interval of reserved labels between them. For each reserved order $\pi$, include in $\mathcal T(\pi)$ every such test arising in its walk with between $2$ and $h-2$ reserved steps. The others will be handled separately.

Fix a base permutation $\omega$. Consider all permutations made from it by at most $r$ transpositions and one block operation of width at most $B$, as in Local.md. No admissibility assumption is needed here. Any reserved prefix sum changes from the base by at most $(r+B)\Delta<a/10$, since in a block operation only the block straddling the prefix boundary matters. Write $X^\omega_u$ for the base sums and put $J(x)=|\{j:T_j<x\}|$. Then at every vertex with $u\ge1$,
$$
 J(X_{u-1})\le j\le J(X_u),\qquad
 J(X^\omega_u-2m-a/10)\le j\le J(X^\omega_u+a/10).
$$
The first bounds hold because all negatives triggered earlier have already been processed. The interval in the second bounds has width less than $3m$. Hence there are at most $4H+2$ choices of $j$ for each $u$.

At a fixed absolute rank, suppose two of these permutations give $u<u'$ positives, hence $j>j'$. If a reserved step occurs strictly between positive positions $u$ and $u'$, we have $X'_{u'-1}\ge X^\omega_u+a-a/10>X_u$, implying $j'\ge j$, impossible. Thus $i(u')-i(u)\le1$. Any one interior count allows at most two values of $u$ by the exception spacing. Count zero belongs to the fixed early walk, and count $h$ occurs only at the last positive count. Since $u$ and the rank determine $j$, there are at most four possible vertices per rank, also counting preliminary ranks.

Therefore each interior reserved cut has at most $2(4H+2)$ vertices in the whole union. Each has at most $2t$ ranks to compare to and four vertices per rank. The number of incident tests is at most $16t(4H+2)\le D$, as required.

## 5. A sparse table for the other comparisons

For each admissible order, consider comparisons at the prescribed distances involving one reserved position or all but one. Each equality would specify one forbidden label in one position, using the total sum of $R$ for complements. Include the resulting bans for **all** admissible orders in one fixed table, whether or not that label was actually used in the order yielding the comparison. We claim the degree in both directions is
$$
 D_0=O\big(tH+(t+H)\lambda\big).
$$

**End positions.** Complementary singleton comparisons can only affect positions $1,h$. Comparisons with a single reserved step starting in the fixed early part can only affect position 1. Their endpoints have reserved counts $(0,h-1),(1,h)$ or $(0,1)$. For count $1$ or $h-1$ the reserved sum varies by at most $\Delta$ across all orders, and for count $h$ it is fixed. Hence, as in Section 4, each of these three nonzero counts has $O(H)$ vertices in all. At a given absolute rank the other endpoint, with its specified count, has at most two possibilities, or just one if in the fixed early walk. Consequently these cases give $O(tH)$ bans in total.

**Other singletons, degree of a label.** The path segment contains one reserved step and possibly one neighboring exception. Positions adjacent in the positive list to an exception account for at most $2c$ positions. Otherwise, for fixed label $x$ and fixed length $\ell\ge2$, the segment must use a group of $\ell-1$ consecutive negatives of total magnitude $x$ to impose that ban. There are at most three possible starts of the group. Before the possible adjacent interchange there was at most one since the magnitudes were sorted, and only two group sums of a fixed length can have changed.

As in Section 3 the first threshold must lie within $2m+\lambda a$ of the reference positive sum just before the reserved step. As the position advances this reference sum increases by at least $a$. Thus there are $O(H+\lambda)$ possible positions per group. Summing over lengths proves the label bound.

**Other singletons, degree of a position.** Fix a reserved position. The path interval in question contains its step and at most one adjacent exception, giving a bounded number of possible lists of positive positions. Fix such a list and let $f$ be the exception's value or zero if absent. For a ban to arise, the negative part must form a nonempty consecutive group of total magnitude in
$$
 [a+f,a+f+\Delta].
$$
This concerns the sums that would impose a ban. It does not assume the actual order realizing the vertex pair already violates that ban.

There are at most $4t$ starts at small negatives remaining in this part of the walk, each allowing at most $t$ group lengths. All later negatives have magnitude at least $a/4$, since even the possible interchange is between two such magnitudes. For each such start at most one group can have sum in the displayed interval, because $\Delta<a/4$.

To count these latter starts, let $X^0$ be the reference sum just before the first positive of the list. The first negative is triggered either by the preceding positive or by one of at most two positives in the list. Its threshold is therefore in
$$
 [X^0-2m-\lambda a,\ X^0+4m+\lambda a].
$$
The thresholds starting at negatives of magnitude at least $a/4$ in this part are spaced by at least $a/4$. There are at most $1+24H+8\lambda$ choices. Each possible group fixes the banned label as its sum of magnitudes minus $f$. This proves the position bound and completes the degree estimate.

## 6. Choosing and repairing the order

Enlarge each banned cell to the same column within $B$ rows on either side. The enlarged degree in either direction is at most $(2B+1)D_0$. By Section 1 the enlarged density can be made smaller than both $2^{-r-4}$ and the absolute constant needed in Balance.md.

Use the selected-set conclusion of Balance.md with this enlarged table. There are cell weights in $[1,\mathrm e]$ on the allowed cells and zero elsewhere such that with probability at least $0.9$ every reserved prefix sum of length $i$ is within $\lambda a/2$ of $i\bar a$. In the very narrow alternative any legal order suffices, so use unit weights on allowed cells.

Apply the weighted form of Local.md with this event, the original table and the tests from Section 4. We obtain an initial order satisfying the event and a block operation producing an order passing its own tests and respecting the original table. Every prefix sum changes by at most $B\Delta<a/10$. Thus this final order is admissible, justifying both the exception placement and the table used above.

Reconstruct the walk using this order. Every comparison at a prescribed distance involves zero, one, between two and $h-2$, $h-1$, or all $h$ reserved steps. The early walk, Section 3, the table and the permutation lemma together exclude equality in every case. All heights are in the band by construction. Reversing the traversal if required gives the claimed permutation.

This is a written proof. The numerical experiments and Lean arithmetic checks for the earlier degree-9 bound do not certify this argument.
