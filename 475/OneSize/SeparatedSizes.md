# Several zero-sum sizes, with no lower bound on the number of labels

Let $m,s\ge1$, $M=m+s$, and let U be a set of distinct nonzero integers in $[-M,m]$ of sum s. Suppose the possible cardinalities of nonempty zero-sum subsets are
$$
 g=g_1<g_2<\cdots<g_t.
$$
If
$$
 g_{i+1}-g_i>g\quad(1\le i<t),
$$
there is a permutation with all partial sums including zero distinct and in $[-m,M]$.

More generally the weak inequalities $g_{i+1}-g_i\ge g$ suffice if there is a zero-sum subset C of size g whose complement T in U is zero-sum-free. In particular, for the weak inequalities it suffices that any two nonempty zero-sum subsets intersect. With strict inequalities the extra condition is automatic. Indeed any zero-sum subset of T and its union with C would give two sizes differing by g.

We use Target.md and OneLength.md. The latter deals with $t=1$. For $t\ge2$, let $k=|T|$, $n=g+k$. We have $g\ge2$ and $k\ge g+1$, since $2g\le g_2\le n-1$. T has sum s, and no member of T equals s since T is zero-sum-free and $k\ge3$.

## The first part

We begin by choosing a positive $d\in C$ and an order of $C\setminus\{d\}$ from zero to $-d$ in the band. Choose a positive $x\in T$ as specified below. The first part of the order is
$$
 (C\setminus\{d\}\text{ in that order}),\quad x,\quad d .
$$
The last three heights are $-d,x-d,x$, all in the band. The only possible length of a zero interval within this part is g, since $g+1<2g$. The two g-intervals have nonzero sum, as d and the first label both differ from x.

There is at most one index $i\in[1,g]$ for which $n-i$ is a possible zero-sum size, by the spacing hypothesis. We require $S_i\ne s$ at this index, where $S_i$ denotes the height. We explain how to do this.

* If $i=g$, require $x\ne s+d$. With d positive this is possible unless C has just one positive d and T has just one positive $x=s+d$. In that exceptional case T has only small negatives, meaning magnitudes at most m. Choose instead d negative in C and x negative in T, again with $x\ne s+d$. T has at least two negatives. All magnitudes in both sets are then at most m, since each set has a single positive and nonnegative total. The same prefix construction works, and the remaining steps have no large negative. In all other cases d and x will be positive.
* If $i=g-1$ then $S_i=-d<0$.
* If $1\le i<g-1$, start with any positive d and bounded order of $C\setminus\{d\}$. If the i-th height is s, let A be the labels through that height and B the rest of $C\setminus\{d\}$. We may replace A by any i-subset of $C\setminus\{d\}$ whose sum is in the band and differs from s. Indeed the elementary sign rule of OneLength.md joins zero to that sum and then to $-d$.
  
  If no such replacement exists, then each $u\in A$, $v\in B$ satisfies $v-u\notin[-M,m]$, by the single exchange test. There is a positive u in A since its sum is s. Hence every v in B satisfies $v<u-M\le -s$. If A had a negative u, taking any such v would give $-M<v-u<m$, impossible. Thus A consists of all positives of C except d, with sum s. In this situation change d to any other positive in C. Failure for the new d would again force the sum of all the other positives to equal s, which is impossible since the labels are distinct.

The required initial order exists by the sign rule used above. In particular for $g\ge3$, the value $S_2$ is fixed before x is chosen.

## The second part

As in OneLength.md, order $V=T\setminus\{x\}$ in reverse with reflected heights $R_j=s-S_{n-j}$, starting at zero and ending at $s-x$. At proper positive rank $1\le j\le k-2$ forbid $s-S_i$ whenever $1\le i\le g$ and $n-j-i$ is a possible zero-sum size. There is at most one such i by the spacing hypothesis.

This tests every remaining possible collision. Intervals starting at the join or later use only T. An interval from the initial zero ending at or after the join has sum equal to a nonempty subset sum of T since the whole set C cancels. Intervals ending at the final height were handled by our choice of the initial part, or use only T. Thus it suffices to get a legal order of V for the indicated marks.

If V has no large negative the result follows from Target.md. This includes the exceptional choice of negative x. If $k\ge6$, the positive deletion consequence at the end of Target.md gives the result directly.

## The small cases

Suppose $3\le k\le5$ and at least one negative is large. At rank $k-2$ the prescribed value is always
$$
 f_{k-2}=s-S_2,
$$
coming from the size g. Choose x so that deleting any large negative $-b$ from V leaves the total $s-x+b$ different from $f_{k-2}$. For $g=2$ this is automatic since $S_2=x-d$ and $d\le m<b$. For $g\ge3$, $S_2$ is independent of x, and there are more positives in T than large negatives by its positive total. This leaves a choice. Moreover the earlier restriction $x\ne s+d$ cannot be required in this last case, since the possible size $n-g=k$ would have to be at least $2g\ge6$.

If V has just one negative, its deletion works whenever the positive mass P of V is at most M. For $P>M$ the single-negative lemma of Target.md gives the result except possibly when V has exactly two positives, $k=4$, and $f_2$ is equal to the total $s-x$ minus a surviving positive. But $g=2$ or 3, so $f_2$ is either $s-x+d$ or $s+d$, both greater than $s-x$.

Now suppose V has at least two negatives. A nonnegative total is already covered by Target.md when $|V|\ge4$, and impossible for $|V|\le3$ in the presence of two negatives with one large. Thus assume the total is negative. All negative deletions fit. If there is just one large negative, delete it. The child is unmarked by our choice and has no large negative. If there are two or more large negatives then T has at least three positives, so $k=5$ with exactly two large negatives and three positives. Both large deletions from V fit and avoid the mark. In each child the two positives have combined mass at least $s-x+b+c>m$ for large magnitudes b and c, and in fact exceed M since $x\le m$ and $b+c>2m$. By fact 2 of the single-negative lemma an unreachable child requires $f_1=u$, $f_2=v-b'$ for the two positives u,v and the remaining large magnitude $b'$. These equalities determine $b'$ uniquely. Hence at least one of the children is reachable.

This proves the claim for all the stated sizes and parameters.
