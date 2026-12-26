# Two maximal arcs of the enclosing circle

**Proposition.** Let $m\ge 4$ and let $S,P,Q$ be three contacts of the smallest enclosing circle of a strictly convex $2m$-gon, with the centre in the interior of the contact triangle. If the three intervening boundary arcs have $m-1,m-1,2$ edges, some vertex determines at least $m$ distinct positive distances. In particular this excludes the support triple $(10,10,2)$ for 22 vertices.

The proof uses the initial rank argument from [TwoPins.md](TwoPins.md), included below, and a Euclidean estimate for the penultimate vertex of a long arc.

## The two chains and the opposite vertex

Put $q=m-1$. Label the polygon in positive cyclic order
$$
 S,A_1,\ldots,A_q=P,U,B_q=Q,B_{q-1},\ldots,B_1.
$$
We may use either orientation as positive. For points $X,Y$ write $d(X,Y)=|X-Y|$.

If $p,p',X,Y$ occur in that order in either orientation, the diagonals $pX,p'Y$ of the quadrilateral have larger total length than $pY,p'X$, by strict triangle inequalities at their crossing. In particular
$$
 d(p,X)\le d(p,Y)\quad\Longrightarrow\quad d(p',X)<d(p',Y).
 \tag{1}
$$
We call this transferring a comparison. When transferring comparisons in a list, we require the listed targets to follow both pins in the stated order.

The contact triangle is acute. For a vertex $C$ strictly inside the boundary arc $SP$ avoiding $Q$, the enclosing disk gives
$$
 \angle SCP\ge \pi-\angle SQP>\pi/2.
 \tag{2}
$$
Indeed, extend the ray $SC$ to the circle and use the inscribed angle theorem and the exterior angle theorem. At the middle vertex of any ordered triple on this arc the angle contains the angle made by the two endpoints of the arc. Thus from each pin on the arc the distances along it in either fixed direction increase strictly. The same holds on the arc $SQ$ avoiding $P$.

Suppose every pin determines at most $q$ distances. At $S$ the two increasing lists of length $q$ exhaust the available values, so
$$
 d(S,A_j)=d(S,B_j)=r_j,\qquad 0<r_1<\cdots<r_q.
$$
Write $d(S,U)=r_k$. We first prove $k\le q-2$.

If $k=q$, the distances from $S$ to $A_2,\ldots,A_q,U,B_q$ increase weakly. Transferring in positive order from $S$ to $A_1$ gives $q+1$ strictly increasing distances. If $k=q-1$, transfer the two lists
$$
 (A_2,\ldots,A_q,B_q),\qquad (A_{q-1},U,B_{q-1})
$$
from $S$ to $A_1$, again in positive order. The first is strictly increasing at $A_1$ and exhausts all $q$ values. Only its last two entries exceed the distance to $A_{q-1}$. Hence the second list forces ties at $A_1$ between $A_q,U$ and between $B_q,B_{q-1}$. Now the list $A_3,\ldots,A_q,U,B_q,B_{q-1}$ increases weakly at $A_1$. Transferring in positive order to $A_2$ gives $q+1$ distinct values. This proves the rank bound.

Next,
$$
 d(A_2,U)\le d(A_2,P),\qquad d(B_2,U)\le d(B_2,Q).
 \tag{3}
$$
For the first assertion, suppose $d(A_2,U)>d(A_2,P)$. At $A_2$ the list $A_3,\ldots,A_q,U$ then has $q-1$ strictly increasing distances. At $S$ the distance to $U$ is at most the distances to $B_q,B_{q-1},B_{q-2}$. For each of these targets $B_j$, transfer in positive order $S,A_2,U,B_j$. At $A_2$ all three distances exceed that to $U$, so they must be equal. Transferring the weakly increasing list $A_4,\ldots,A_q,U,B_q,B_{q-1},B_{q-2}$ to $A_3$ in positive order gives $q+1$ distinct distances. For the second assertion use the negative order $S,B_2,U,A_j$ and then transfer from $B_2$ to $B_3$ in negative order, with the letters interchanged.

In particular, when $m=5$ the last transfer on the $A$ side uses $A_4,U,B_4,B_3,B_2$, five distinct targets after $A_2,A_3$. When $m=4$ the initial segment $A_4,\ldots,A_q$ is empty and the four targets are $U,B_3,B_2,B_1$. The reversed lists have the same lengths.

By (1) in positive order $A_1,A_2,P,U$ and negative order $B_1,B_2,Q,U$, (3) implies
$$
 d(A_1,U)<d(A_1,P),\qquad d(B_1,U)<d(B_1,Q).
 \tag{4}
$$

## A bound on the initial chord

Since $d(S,P)=d(S,Q)$, choose coordinates and scale with
$$
 S=(0,0),\qquad P=(1,h),\qquad Q=(-1,h),\qquad h>0,\qquad R^2=1+h^2.
$$
The enclosing circle has centre $(0,R^2/(2h))$. From $P$ the chain back to $S$ gives $q$ distinct distances, with largest $R$. Therefore $R\ge d(P,Q)=2$ and $h\ge\sqrt3$.

Every interior vertex $(X,Y)$ of the $A$ chain has $0<Y<h$ and $X>0$. Indeed it is opposite $Q$ across the line $SP$, so $X>Y/h$, and membership in the disk gives $X^2+Y^2\le R^2Y/h$. The reflected statements hold for the $B$ chain. Write $U=(u,v)$. Since $U$ is opposite $S$ across $PQ$, we have $v>h$. The disk gives $|u|<1$, as its centre is below the line $PQ$.

Put $A_1=(x,y)$, $B_1=(-x',y')$ and $r=r_1$, with all four coordinates $x,x',y,y'$ positive. The first inequality in (4) gives
$$
 0<(1-u)(1+u-2x)+(h-v)(h+v-2y).
$$
The second term is negative, so $x<(1+u)/2$. Likewise $x'<(1-u)/2$. In particular
$$
 x+x'<1. \tag{5}
$$

## Two forced equalities at one endpoint

For any $j<q$ the expression
$$
 d(P,B_j)^2-d(P,A_j)^2+d(Q,A_j)^2-d(Q,B_j)^2
$$
is positive, being four times the horizontal separation of $A_j,B_j$. The distance to $A_1$ is the second largest at $P$, and the distance to $B_1$ is the second largest at $Q$. Thus at least one of $d(P,B_1),d(Q,A_1)$ equals $R$. If both do, orient the labeling so $d(P,B_2)>d(P,A_2)$, possible by the positive expression at $j=2$. Otherwise orient it so $d(P,B_1)=R$, reflecting the coordinates if necessary.

Transfer the tie $d(P,S)=d(P,B_1)$ in negative order $P,A_1,S,B_1$. It follows that
$$
 d(A_1,B_1)>r. \tag{6}
$$
Also $d(Q,A_1)\le R=d(P,B_1)$ gives $hy-x\ge hy'-x'$. Since $x^2+y^2=(x')^2+(y')^2=r^2$, this implies $x\le x'$ and $y\ge y'$.

At $A_1$ the $q$ targets $A_2,\ldots,A_q,Q$ give strictly increasing distances, the last comparison following by transfer in positive order $S,A_1,P,Q$. Hence $d(A_1,A_2)\le d(A_1,S)=r$ and
$$
 r_2\le 2r. \tag{7}
$$

We show that $d(P,B_2)>d(P,A_2)$ also holds if $d(Q,A_1)<R$. In this case $d(Q,A_1)\le d(Q,B_1)$. By (5), (6) and $y\ge y'$,
$$
 r^2<(x+x')^2+(y-y')^2
 \le (x+x')^2+y^2-(y')^2
 =2x'(x+x')<2x'.
$$
Identify points with their vectors from $S$. The tie $d(P,B_1)=R$ gives $P\cdot B_1=r^2/2$. Thus
$$
 Q\cdot A_1\ge Q\cdot B_1=r^2/2+2x'>3r^2/2.
$$
By the ray order at $S$, the ray through $A_2$ is strictly closer in angle to $SQ$ than the ray through $A_1$. Therefore
$$
 \frac{Q\cdot A_2}{r_2}>\frac{Q\cdot A_1}{r}
 >\frac{3r}{2}\ge\frac{r+r_2}{2}.
$$
In particular $Q\cdot(A_2-A_1)>(r_2-r)(r+r_2)/2$, so $d(Q,A_2)<d(Q,A_1)\le d(Q,B_1)$. The next smaller available distance at $Q$ is $d(Q,B_2)$. Hence $d(Q,A_2)\le d(Q,B_2)$, and the positive squared-distance sum at $j=2$ gives the desired inequality.

Now let $C=A_{q-1}$. Transfer in negative order $P,C,S,B_1$ to see that
$$
 d(C,A_{q-2})<\cdots<d(C,A_1)<d(C,S)<d(C,B_1)
$$
are all $q$ available values. If $d(P,B_2)=R$, transfer in negative order $P,C,B_1,B_2$ would give $d(C,B_2)>d(C,B_1)$, impossible. Since $d(P,B_2)>d(P,A_2)$, only one value remains. We have proved
$$
 d(P,B_1)=d(P,S),\qquad d(P,B_2)=d(P,A_1).
$$
Transferring the second tie in negative order $P,C,A_1,B_2$ gives $d(C,B_2)>d(C,A_1)$. Hence $d(C,B_2)\ge d(C,S)$.

## Two incompatible bounds on the last edge

The last comparisons give
$$
 C\cdot B_2\le r_2^2/2,\qquad
 P\cdot B_2-r_2^2/2=P\cdot(A_1-B_1).
$$
Since $x+x'>0$, $y-y'\ge0$ and $h\ge1$, (6) implies
$$
 P\cdot(A_1-B_1)=(x+x')+h(y-y')\ge |A_1-B_1|>r.
$$
By (7) and Cauchy's inequality,
$$
 r<(P-C)\cdot B_2\le |P-C|r_2\le 2r|P-C|.
$$
Thus $|P-C|>1/2$.

On the other hand the opposite-rank bound gives $|SC|=r_{q-1}>|SU|>h$. From (2),
$$
 \cos\angle SCP\le-\cos\angle SQP=-1/R.
$$
Writing $z=|P-C|$, the cosine law yields
$$
 R^2\ge |SC|^2+z^2+2|SC|z/R>h^2+z^2+2hz/R.
$$
Consequently $z^2+2(h/R)z<1$. Since $h/R\ge\sqrt3/2>3/4$, this implies $z<1/2$, a contradiction.


## A restriction when the next arc is one edge shorter

The following additional conclusion applies when $m\ge4$ and the arcs $SP,SQ,PQ$ have $q,q-1,3$ edges respectively. Under the same enclosing-circle hypotheses, if every vertex determines at most $q=m-1$ distances, then
$$
 |PQ|<|SP|.
$$
In particular this excludes the equilateral contact triangle for arcs $(10,9,3)$ at order 22.

Write the cyclic order as $S,A_1,\ldots,A_q=P,U,V,Q=B_{q-1},\ldots,B_1$ and put $C=A_{q-1}$. The $q$-edge chain forces $SP=R$ to be the largest distance at both $S$ and $P$, so $PQ\le R$. Suppose $PQ=R$. Transfer the tie $PS=PQ$ in reverse order $P,C,S,Q$. The $q$ distances from $C$ to $A_{q-2},\ldots,A_1,S,Q$ strictly increase and exhaust the values at $C$. In particular $PB_1=R$ is impossible, since the tie $PS=PB_1=PQ$ would transfer in reverse order $P,C,S,B_1,Q$ and insert a further distance between $CS,CQ$.

Put $r_j=SA_j$. If $SQ<R$, the $q-1$ increasing distances on the $SQ$ chain must be $r_1,\ldots,r_{q-1}$. This would give $SB_1=r_1$. But
$$
 \angle PSB_1>\angle PSQ=\angle SQP>\angle PSA_j\qquad (1\le j<q).
$$
The first comparison follows by ray order, the equality from $SP=PQ$, and the last comparison from (2) in triangle $SPA_j$. Thus $SB_1=r_1$ implies $PB_1>PA_1$ by the cosine law, forcing $PB_1=R$, already impossible.

It follows that $SQ=R$ and the contact triangle is equilateral. Again $SB_1=r_1$ is impossible, so the single skipped rank on this chain is the first and $SB_1=r_2$. The same angular comparison now gives $PB_1>PA_2$, hence $PB_1=PA_1$. Transferring in reverse order $P,C,A_1,B_1$ yields $CB_1>CA_1$, forcing $CB_1\ge CS$.

Normalize $R=2$ and take $S$ as origin. The tie $SP=SQ$ transfers in positive order $S,A_1,P,Q$, so $A_1$ sees strictly increasing distances to $A_2,\ldots,P,Q$. Hence $A_1A_2\le r_1$ and $r_2\le2r_1$. Since $\angle SA_1P\ge120^\circ$, the cosine law and strict triangle inequality give
$$
 R^2-PA_1^2\ge r_1(r_1+PA_1)>2r_1.
$$
The relations $PB_1=PA_1$, $CB_1\ge CS$ imply
$$
 (P-C)\cdot B_1\ge(R^2-PA_1^2)/2>r_1.
$$
Thus $PC>1/2$ by $|B_1|=r_2\le2r_1$.

Finally $SU>\sqrt3$, because $U$ lies beyond the chord $PQ$ of the equilateral triangle. Also $SU<R$, since a three-way tie at $S$ among $P,U,Q$ would transfer to $A_1$ and produce $q+1$ distinct distances to $A_2,\ldots,P,U,Q$. Consequently $SC=r_{q-1}\ge SU>\sqrt3$. The angle $\angle SCP\ge120^\circ$ gives
$$
 4\ge SC^2+PC^2+SC\cdot PC>3+PC^2+\sqrt3\,PC,
$$
forcing $PC<1/2$, a contradiction.
