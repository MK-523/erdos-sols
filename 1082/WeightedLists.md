# Weighting the two polynomial tests

**Proposed theorem.** Suppose a planar set of $n\ge2$ points with no three collinear satisfies the field and valuation hypotheses of [OddRamification.md](OddRamification.md), with odd residue characteristic $p\ge5$. Then
$$
 n<p(p-1)+2\quad\Longrightarrow\quad D(P)\ge\lfloor n/2\rfloor .
$$
The point is to count a complete list with weight two. The corresponding test polynomial has half the degree in each variable of the test for a list with one defect. The weighted intersection bound is thus the same for all pairs of tests.

## Reduction

Take a smallest counterexample for this $p$, with $n<p(p-1)+2\le p^2$. Use the notation of [OddRamification.md](OddRamification.md) and [Quadratic.md](Quadratic.md). There are $r$ occupied residue classes $P_i$ of sizes $a_i$, $a=\max a_i$, $u$ internal lengths and $v$ crossing lengths. We have $k=u+v=n/2-1$ and $u\ge\lfloor a/2\rfloor$. The argument of (2)–(3) in the first note gives $a<n/2$. The repeat argument there through (9) gives $a\ge u+3$. For clarity, the steps used here apply also at $p=5,7$.

* At a pin in $P_i$ the sum of the numbers of repeated targets, counted separately in each other class, is at least $n-a_i-2v=2u+2-a_i$. The global upper bound is $nu-\sum_i a_i(u+1-a_i)_+$, by (1) of the first note.
* Thus $a\ge u+2$. At equality every class has size $a$ and the outside witness budget of every target class is saturated. Equality in the internal estimate then forces each pin to see every internal length within its own class. Equality in the repeat estimate forces every available crossing length to occur at that pin, since the sum of the available palette sizes in the two directions is at most $2v$. Every point is incident to the diameter, so all are exposed vertices, contradicting Altman's convex polygon theorem.

Thus $a\ge5$ and $u\ge2$. Equations (4)–(7) of the first note, which use only odd characteristic, give a line $H$ of $p$ occupied labels through a largest class, with minimum size $m\ge2$. In fact $m\ge3$, since equality $m=2$ would force $2(u-1)\le0$ in (7). As there,
$$
 m(p(u+1)-n)\le n(m-2)/2,\quad a\le2u+1<3n/p<3p.
$$
In particular $r\ge p$.

## A size obstruction

We show $a\ge p$. This already holds if $p=5$, so suppose $p\ge7$ and $a<p$. For pins $x\in P_i$ and targets $P_j$ with $j\ne i$ use the list cost of [Quadratic.md](Quadratic.md),
$$
 e(x,j)=c+b-2T(x,j),\quad c=a_j,\quad b=B_{j-i},
$$
where $T$ counts the distinct lengths seen and $b$ counts the full palette for the unsigned difference. The total cost satisfies
$$
 \sum_i\sum_{x\in P_i}\sum_{j\ne i} e(x,j)
 \le\sum_i a_i\big(a_i-2-2(u+1-a_i)_+\big). \tag{1}
$$
Indeed the total of $c-T$ has the repeat bound above, and $\sum_{j\ne i}(b-c)\le 2v-n+a_i$.

Fix $i$ and put $s=a_i$. Use only the $h$ targets with $|c-b|\le1$ and $p\nmid b$. A skipped target costs at least one on each list since $c<p$. On each retained target assign weight $w(x,j)=(2-e(x,j))_+$. When $b=c$ this is two on complete lists and zero otherwise. When $|c-b|=1$ the weight is one on lists with exactly one defect and zero otherwise. Define $z_x=\sum_j w(x,j)$ over retained targets and $z=s^{-1}\sum_{x\in P_i}z_x$. The cost of the lists of this source class is at least $s(r-1+h-z)$. In view of (1), it suffices to prove for each class that
$$
 z<L=h+r+1-s+2(u+1-s)_+ . \tag{2}
$$

Apply the two polynomial tests of [Quadratic.md](Quadratic.md) to the retained targets. They work for $p\ge7$ since their reductions are nonzero multiples of $Q_j$ or $Q_j^2$, with $Q_j=(X-j)(Y-j)-(i-j)^2$. Their degrees in each variable are $d_j=1$ for a complete list test and $d_j=2$ for a one-defect test. For distinct targets $j,j'$ the resultant in $Y$ is nonzero by the same argument with different poles. Its degree in $X$ is at most $2d_jd_{j'}$ because each determinant term contains exactly $d_{j'}$ coefficients of the first polynomial and $d_j$ of the second. At each common pin the product of the two positive weights is $4/(d_jd_{j'})$. Thus
$$
 \sum_{x\in P_i} w(x,j)w(x,j')\le8.
$$
Since $w^2\le2w$, summing over ordered distinct targets and using convexity gives
$$
 sz(z-2)\le \sum_{x\in P_i}z_x(z_x-2)\le8h(h-1). \tag{3}
$$

As $s\le r-1$, we have $L\ge h+2$. For $h\le1$ use $z\le2h$. For $s\ge8$ and $h\ge2$ we have $sL(L-2)>8h(h-1)$. For $s\le2$ use $u\ge2$ to get $L>2h$. Finally suppose $3\le s\le7$ and $h\ge2$. The ratio $L(L-2)/(h(h-1))$ decreases in $h$, as $L=h+C$ with $C\ge2$. It suffices to set $h=r-1$ and check
$$
 s(2r-s)(2r-s-2)>8(r-1)(r-2).
$$
At $r=7$ the differences for $s=3,4,5,6$ are $57,80,75,48$. For $s=7$ start at $r=8$, with difference $105$. Each difference increases thereafter, by expansion. This proves (2) by (3), giving the contradiction.

## From a large class to the order

We now have $p\le a<3p$. Use the grouping argument up to (3) of [Quadratic.md](Quadratic.md). We give the small-prime details. For pairs of opposite nonzero labels about the largest class along $H$, the combined sizes $s$ are at least six. The sum of
$$
 \max\{\min(3s,a,2a-s),\, 2\sqrt{2as}-2s\}
$$
is at most $a-2$, since the same formula contributes nonnegatively off the line. Thus each pair has size greater than $a$ or less than $a/3$. Let $t$ count the latter pairs. The former pairs have total deficit below $2a$ per pair summing to at most $a-2$, and hence $n\ge(p-1-2t)a+2$. The case $t=0$ gives the theorem.

Suppose $t\ge1$, so $a>18$. Each small pair contributes at least $2\sqrt{12a}-12$. In particular $a+10\ge2\sqrt{12a}$ forces $a\ge24$. Also $a\ge12t^2$. The permutation argument in [Quadratic.md](Quadratic.md) applies unchanged when $p\ge10t+9$, using $n<p^2$ and $m\ge3$. It pairs every site with a site of another residue with translation variation at least $a$, contradicting the repeat budget. Hence $p\le10t+8$ and $a<30t+24$. If $t\ge2$ then $a\ge48$ and each small pair contributes at least $\sqrt{27a}$, implying $a\ge27t^2>30t+24$. Thus $t=1$ and $p\le17$. Since $24\le a<3p$ we have $11\le p\le17$. Now
$$
 n\ge24(p-3)+2>p(p-1)+2 .
$$
This is the final contradiction.

For example, if the normalized squared distances are rational, a prime $p\ge5$ occurring to odd exponent in the squared height of a third point gives this range by the valuation construction in [OddRamification.md](OddRamification.md). The unrestricted half bound remains open in this argument.
