# A two-pin criterion and a count of early decreases

Let $v_i$ be the counterclockwise vertices of a strictly convex $2m$-gon with indices taken modulo $2m$, where $m\ge5$. At $v_i$ the two directed lists are the distances to $v_{i+k}$ and to $v_{i-k}$ respectively for $k=1,\ldots,m$. Write $M_s$ when each list increases strictly through its first $s$ entries.

**Two-pin criterion.** Suppose two pins at cyclic separation one, two or three have $M_{m-1}$. Then some vertex determines at least $m$ different distances.

**Counting consequence.** If every vertex determines fewer than $m$ distances, the pins with $M_{m-1}$ are spaced at least four apart. Also, at least $\lceil 2m/3\rceil$ of the $4m$ directed lists fail to increase strictly through their first $m-2$ entries. In particular, a counterexample with 22 vertices requires at least eight different directed lists with a weak decrease among their first nine entries.

## Bounding the rank of the opposite distance

Write $d(a,b)=|v_a-v_b|$. In a strictly convex quadrilateral the sum of the diagonals exceeds the sum of either pair of opposite sides, by the strict triangle inequalities at their intersection. In particular for $2\le k<l\le 2m-1$,

$$
 d(1,l)-d(1,k)>d(0,l)-d(0,k). \tag{1}
$$

Thus every weak increase in the forward distances from $v_0$ between these two targets transfers to a strict increase at $v_1$.

Suppose every vertex determines fewer than $m$ distances. Suppose $v_0$ has $M_{m-1}$. Its two strictly increasing lists of length $m-1$ must agree entry by entry. Write

$$
 D(k)=d(0,k)=d(0,-k)\qquad (1\le k\le m-1).
$$

The opposite distance $d(0,m)$ belongs to the same list. We claim

$$
 d(0,m)\le D(m-3). \tag{2}
$$

If $d(0,m)=D(m-1)$, then $v_0$ sees weakly increasing distances to $v_2,\ldots,v_{m+1}$. By (1) all $m$ distances from $v_1$ to these targets increase strictly, a contradiction.

If $d(0,m)=D(m-2)$, apply (1) to the two lists of targets

$$
 v_2,\ldots,v_{m-1},v_{m+1}
 \qquad\text{and}\qquad
 v_{m-2},v_m,v_{m+2}.
$$

At $v_0$ the first list ends in a tie and the second is a three-way tie. At $v_1$ both lists increase strictly. The first list now exhausts the $m-1$ possible values. Only two of those values exceed $d(1,m-2)$, and the second list uses both of them. Therefore

$$
 d(1,m-1)=d(1,m),\qquad d(1,m+1)=d(1,m+2).
$$

So $v_1$ sees weakly increasing distances to $v_3,\ldots,v_{m+2}$, which become $m$ strictly increasing distances at $v_2$ by (1) with shifted indices. This proves (2).

## Two nearby pins

Suppose $v_0,v_s$ both have $M_{m-1}$ with $1\le s\le3$. The strict quadrilateral inequality gives

$$
 d(0,m)+d(s,m+s)>d(0,m+s)+d(s,m).
$$

But each summand on the left is at most the corresponding summand on the right, by (2) at the two pins and $m-s\ge m-3$. This proves the criterion.

## Two forced early decreases

Call a directed list defective if it fails to increase strictly through its first $m-2$ entries. Under the same counterexample assumption, a pin $v_0$ with $M_{m-1}$ forces a defective forward list at $v_2$ and a defective backward list at $v_{-2}$.

For the forward assertion, suppose the distances from $v_2$ to $v_3,\ldots,v_m$ increase strictly. By (2) we have

$$
 d(0,m)\le d(0,m+j)\qquad (1\le j\le3).
$$

Transferring each comparison to $v_2$ by the strict quadrilateral inequality gives $d(2,m)<d(2,m+j)$ for $1\le j\le3$. But $d(2,m)$ already ends a strictly increasing list of length $m-2$. Thus all three larger distances must agree, and the distances at $v_2$ to $v_3,\ldots,v_{m+3}$ increase weakly. Transferring to $v_3$ gives $m$ strictly increasing distances to $v_4,\ldots,v_{m+3}$, a contradiction. The backward assertion follows by reversing the order.

## Counting directed lists

Let $D$ count defective lists. Assume no vertex determines $m$ distances.

For each edge $v_jv_{j+1}$ let $r_j$ be the real index of the other intersection of its perpendicular bisector with the polygon boundary, using linear interpolation and the lift $j+1<r_j<j+2m$. Label edge $j$ by $+$ if $r_j\ge j+m+1$ and by $-$ otherwise. On the indicated open boundary arc a point is closer to $v_{j+1}$ before $r_j$ and closer to $v_j$ after $r_j$.

Index a pin by $t$ when it is $v_{t+m}$, so that both lists end at $v_t$. Each list must have a weak decrease somewhere. In the forward list a weak decrease in the last two steps requires a $+$ label among $t-2,t-1$, since for such a crossing at edge $j$ one needs $r_j\ge t+m$. In the backward list it requires a $-$ among $t,t+1$, since one needs $r_j\le t+m$.

Let $E$ count consecutive equal-label pairs in the circular word of $2m$ edge labels. A $++$ pair at $j,j+1$ forces a defective backward list at $t=j$, and a $--$ pair forces a defective forward list at $t=j+2$. These are $E$ distinct directed lists. In particular $E\le D$.

Whenever the four labels at $t-2,\ldots,t+1$ are $-+-+$ and neither list at $t$ is defective, that pin satisfies $M_{m-1}$. Indeed a weak decrease at step $m-1$ would require a $+$ at $t-2$ or a $-$ at $t+1$. Call such a four-label pattern a candidate, before checking for defects.

If $E=0$ the labels alternate and there are exactly $m$ candidates. Otherwise, $E>0$. Split the circular word at every equal-label pair into $E$ alternating strings. Within each string the candidate indices form one sequence spaced by two, possibly empty. For a string of length $L$ with first and last signs $a,z\in\{-1,1\}$, its candidate count is at least

$$
 \frac{L-3}{2}+\frac{z-a}{4}.
$$

For odd $L$ the bound is $(L-3)/2$. For even $L$ it is $(L-2)/2$ starting with a minus sign and $(L-4)/2$ starting with a plus sign, by counting the possible starts of $-+-+$. The last sign of each string equals the first sign of the next, so the total number of candidates is at least $m-3E/2$.

The four labels at a candidate alternate, so none of the $E$ forced defects occurs there. Each of the remaining $D-E$ defective lists spoils at most one candidate. For each unspoiled candidate $t$, the preceding section forces a defective forward list at $t+2$ and a defective backward list at $t-2$. Neither is among the $E$ forced defects. The first would require a $--$ pair at $t,t+1$, and the second would require a $++$ pair at $t-2,t-1$. Both pairs actually have labels $-+$.

Different unspoiled candidates force different directed lists, since either direction and the index determine the candidate. Hence the number of unspoiled candidates is at most $(D-E)/2$. Adding the bounds for spoiled and unspoiled candidates gives

$$
 m-\frac{3E}{2}\le (D-E)+\frac{D-E}{2},
$$

so $D\ge 2m/3$, as claimed.
