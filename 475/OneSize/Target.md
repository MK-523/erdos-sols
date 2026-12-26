# Avoiding one prescribed height at every rank inside a band

Let $m,s\ge1$ and $M=m+s$. All labels below are distinct nonzero integers in $[-M,m]$. At every positive rank j one may mark at most one height $f_j$. A path is legal if all heights including its initial zero lie in $[-m,M]$ and no marked height is used at its specified rank. A legal path need not be simple.

**Theorem.** For any set of $n\ge4$ labels of total s with the final height unmarked there is a legal ordering, regardless of the choices of marks. The small exception is genuine. With $m=4$, $s=2$ and labels $3,4,-5$, the only bounded orders start with $3,-5$ or $4,-5$. The marks $f_1=3$, $f_2=-1$ exclude both.

We prove a more flexible induction for subsets whose total may differ from s. The initial height is always zero. Call a set admissible when its total lies in $[-m,M]$ and is unmarked at the final rank. We seek to show it is reachable, meaning that a legal ordering exists. When working backwards, a label fits as a last step if deleting it leaves a total in the band, before testing the mark. Different deletions give different totals.

Write P for the mass of the positive labels, p for their number, and write $-b$ for negative labels with positive magnitude b. Call b large if $b>m$. Put
$$
 H=P-\sum_{b>m}(b-m).
$$
If the current total is z then
$$
 z=H-\sum_b\min(b,m).
$$

## No large magnitude

Every admissible set with no large b is reachable. For size at least two, at least two deletions fit. If $z\ge0$ all positive labels can be deleted. With just one positive, deleting any negative also fits since the resulting sum is bounded above by that positive. If $z<0$ all negatives can be deleted. With just one negative, deleting any positive also fits since the resulting sum is bounded below by that negative. At least one fitting deletion avoids the mark, and we conclude by induction. The empty set and any admissible singleton are immediate.

## One negative, of large magnitude b

Suppose the set consists of p positives and just $-b$, with $b>m$. Write $r=b-m\le s$. We first record three facts, always assuming admissibility.

1. If $P\le M$, failure of reachability requires $f_p=P$. Indeed otherwise put $-b$ last. Moreover, if at least two positive labels a satisfy $P-a\ge r$, reachability holds even if $f_p=P$. Choose such an a with $P-a$ unmarked at rank $p-1$, place the other positives first, and finish with $-b,a$. The penultimate height is $P-a-b$ and differs from P.
2. If $P>M$ and $p=2$, both positive labels exceed s since each is at most m. Calling them u and v, both $u,-b,v$ and $v,-b,u$ are bounded. Failure therefore requires, after possibly interchanging u and v, that $f_1=u$ and $f_2=v-b<0$.
3. If $P>M$ and $p\ge3$, the set is reachable. In fact deleting any positive a fits since $P-a>s\ge r$. At most one deletion hits the mark $f_p$. Among the others, an unreachable child of positive mass $P-a\le M$ requires $f_{p-1}=P-a$, singling out at most one a. For mass $P-a>M$ invoke induction if $p-1\ge3$. If $p-1=2$, fact 2 requires that the surviving positive pair be exactly $\{f_1,f_2+b\}$, again singling out at most one a. The two possible kinds of unreachable children in this last case cannot coexist, since one requires $f_2>0$, the other $f_2<0$. At most two deletions in total are blocked, which proves the claim.

In particular when $H\ge m$ we have $P\ge b$ and every positive a satisfies $P-a\ge r$. Here $p\ge2$. Failure with a single negative requires $p=2$, $P>M$ and the obstruction in fact 2.

## Several negatives

Suppose an admissible set has at least one large b, $H\ge m$, and at least two negative labels. We claim failure requires all the following conditions.

* There are exactly two positives u,v and two negatives $-b,-c$, with $b>m$.
* $P>M$, $z<0$, and, for suitable naming of the labels,
  $f_1=u$, $f_2=v-b$, $f_3=P-c$.

For fixed positives these equations determine both negatives, since $f_1$ picks u, $f_2$ then picks b and $f_3$ picks c. For fixed negatives the equations likewise determine both positives, since $f_3-f_1-f_2=b-c$ picks the assignment of b and c, and $u=f_1$, $v=f_2+b$.

We prove the claim by induction on set size. We have $p\ge2$ since $P>m$. Write q for the number of negatives.

**Negative total.** If $z<0$, all negatives fit as deletions and H does not decrease under any such deletion. At most one child is marked. For $q\ge3$, among the unmarked children at most one can fail, by the induction claim and the fact that for fixed positives the exceptional child has uniquely determined negatives. Thus some child works. For $q=2$ at most one unmarked child can fail, and then only by the single-negative obstruction with $p=2$, $P>M$, $f_1=u$, $f_2=v-b$. Indeed the last two marks determine the surviving large b. The other child must therefore be marked, giving precisely $f_3=P-c$.

**Nonnegative total and $H\ge2m$.** All positive deletions fit, and each leaves $H'\ge m$. We have $p\ge3$. Among the deletions at most one is marked and at most one unmarked child can fail, by the uniqueness for fixed negatives in the induction claim. Thus a child works.

**Nonnegative total and $H<2m$.** There is just one large magnitude b, since two would imply $z<0$. Deleting any small negative fits, as the resulting total is at most $H-m<m$. When $q\ge3$ there are at least two small negative deletions, and every unmarked one succeeds by induction since its total is nonnegative.

It remains to handle $q=2$. Denote the small magnitude by c. If $p\ge3$ the deletion of $-c$ works unless it is marked, by the single-negative result. If it is marked, $f_{p+1}=P-b$ and all positive deletions fit and are unmarked. Delete a positive a and then $-c$. This gives a bounded total $P-a-b$ since $P-a\ge b-m$ and $P-b=H-m<m$. At most one choice of a hits $f_p$ and at most one leaves an unmarked but unreachable set by facts 1–3 above. Indeed positive mass at most M requires $f_{p-1}=P-a$ for failure, whereas positive mass greater than M requires $p-1=2$ and the surviving pair $\{f_1,f_2+b\}$, with $f_2<0$. So a choice works.

Finally suppose $p=2$. Both positive deletions fit. After either, delete $-b$, leaving a pair with one surviving positive v and $-c$, always bounded. If neither positive deletion was marked, at least one of these two pairs is unmarked and works. Otherwise no negative deletion can be marked. If deleting $-b$ from the original set fits, it therefore succeeds. If it does not, $P-c>M$, so each positive exceeds $s+c$. Failure on deleting $-c$ would require $f_2<0$ by the single-negative result. In that case take the unmarked positive deletion and then delete $-b$, since $v-c>0$ avoids this mark.

This proves the induction claim. For the input in the theorem $z=s>0$, and in the presence of any large negative we have $H=s+\sum_b\min(b,m)\ge m$. The several-negative exception is excluded by $z>0$ and the single-negative exception by $n\ge4$. The same reasoning works for any admissible set of size at least four and **nonnegative** total in the band, with the original parameters m and s unchanged.

## Deleting a positive step from a positive-total set

The following useful consequence handles a possibly negative endpoint. Suppose T is a set as in the theorem with sum s and $x\in T$ is positive. If $|T|\ge6$ then $V=T\setminus\{x\}$ is reachable for arbitrary marks at its proper positive ranks. Its endpoint $s-x$ is in the band.

If V has no large negative the result is immediate. If it has at least two, $H\ge s-x+2m\ge m$, so the induction claim applies, its four-label exception excluded. Suppose V has exactly one large negative $-b$, and put $r=b-m$. Its positive mass P satisfies
$$
 P\ge s+b-x\ge s+r\ge2r.
$$
If V has no other negative, the single-negative lemma applies. More generally, any such single-negative set with $P\ge2r$ and at least three positives is reachable when admissible. Indeed at most one positive exceeds $P-r$, so fact 1 or fact 3 applies.

For at least two negatives only the case of negative total needs checking. Every negative deletion then fits. Deleting $-b$ works unless its child is marked, since no large negative remains. If that child is marked then every other negative deletion is unmarked. If there is only one other negative, deleting it works by the preceding paragraph, since at least three positives remain.

Finally suppose there are two or more other negatives. After deleting any one of them the child has size at least four, so it works if its total is nonnegative. If its total is negative, deleting $-b$ fits and again works unless the resulting grandchild is marked. These grandchildren have distinct totals as the first deletion varies, so at most one can be marked. This proves the consequence.
