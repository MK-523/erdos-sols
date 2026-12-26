# A two-pin criterion and a count of early decreases

Let $v_i$ be the counterclockwise vertices of a strictly convex $2m$-gon with indices taken modulo $2m$, where $m\ge4$. At $v_i$ the two directed lists are the distances to $v_{i+k}$ and to $v_{i-k}$ respectively for $k=1,\ldots,m$. Write $M_s$ when each list increases strictly through its first $s$ entries.

**Two-pin criterion.** Suppose two pins at cyclic separation one or two have $M_{m-1}$. Then at least one of the vertices on the shorter arc between them, including its endpoints, determines at least $m$ different distances.

**Counting consequence.** If every vertex determines fewer than $m$ distances, the pins with $M_{m-1}$ are spaced at least three apart. Also, at least $\lceil 2m/5\rceil$ of the $4m$ directed lists fail to increase strictly through their first $m-2$ entries. In particular, a counterexample with 22 vertices requires at least five different directed lists with a weak decrease among their first nine entries.

## Proof of the two-pin criterion

Write $d(a,b)=|v_a-v_b|$. In a strictly convex quadrilateral the sum of the diagonals exceeds the sum of either pair of opposite sides, by the strict triangle inequalities at their intersection. In particular for $2\le k\le 2m-2$,

$$
 d(1,k+1)-d(1,k)>d(0,k+1)-d(0,k). \tag{1}
$$

Thus every strict increase in the forward distances from $v_0$ between these two targets transfers to $v_1$. So does an equality, which becomes a strict increase.

Relabel the two pins $v_0,v_s$, with $s=1$ or $2$. Suppose neither determines $m$ distances. At each pin the two strictly increasing lists of length $m-1$ must agree entry by entry. Write

$$
 D_j(k)=d(j,j+k)=d(j,j-k)\qquad (j=0,s,\quad 1\le k\le m-1).
$$

The opposite distance $d(j,j+m)$ belongs to the same list. Applying the strict quadrilateral inequality to $v_0,v_s,v_m,v_{m+s}$ gives

$$
 d(0,m)+d(s,m+s)>d(0,m+s)+d(s,m)=D_0(m-s)+D_s(m-s).
$$

For $s=1$ this is impossible, since each opposite distance is bounded above by the corresponding $(m-1)$st distance.

For $s=2$ at least one opposite distance exceeds the corresponding $(m-2)$nd distance. By reversing the indexing about $v_1$ if necessary, take $d(0,m)>D_0(m-2)$. It must equal $D_0(m-1)$. In particular

$$
 d(0,2)<d(0,3)<\cdots<d(0,m-1)=d(0,m)=d(0,m+1).
$$

By (1) all $m$ distances from $v_1$ to $v_2,\ldots,v_{m+1}$ increase strictly. This proves the criterion.

## Counting directed lists

Call a directed list defective if it fails to increase strictly through its first $m-2$ entries. Let $D$ count defective lists. Assume no vertex determines $m$ distances.

For each edge $v_jv_{j+1}$ let $r_j$ be the real index of the other intersection of its perpendicular bisector with the polygon boundary, using linear interpolation and the lift $j+1<r_j<j+2m$. Label edge $j$ by $+$ if $r_j\ge j+m+1$ and by $-$ otherwise. On the indicated open boundary arc a point is closer to $v_{j+1}$ before $r_j$ and closer to $v_j$ after $r_j$.

Index a pin by $t$ when it is $v_{t+m}$, so that both lists end at $v_t$. Each list must have a weak decrease somewhere. In the forward list a weak decrease in the last two steps requires a $+$ label among $t-2,t-1$, since for such a crossing at edge $j$ one needs $r_j\ge t+m$. In the backward list it requires a $-$ among $t,t+1$, since one needs $r_j\le t+m$.

Let $E$ count consecutive equal-label pairs in the circular word of $2m$ edge labels. A $++$ pair at $j,j+1$ forces a defective backward list at $t=j$, and a $--$ pair forces a defective forward list at $t=j+2$. These are $E$ distinct directed lists. In particular $E\le D$.

Whenever the four labels at $t-2,\ldots,t+1$ are $-+-+$ and neither list at $t$ is defective, that pin satisfies $M_{m-1}$. Indeed a weak decrease at step $m-1$ would require a $+$ at $t-2$ or a $-$ at $t+1$. Call such a four-label pattern a candidate, before checking for defects.

Suppose first $E>0$. Split the circular word at every equal-label pair into $E$ alternating strings. Within each string the candidate indices form one sequence spaced by two, possibly empty. For a string of length $L$ with first and last signs $a,z\in\{-1,1\}$, its candidate count is at least

$$
 \frac{L-3}{2}+\frac{z-a}{4}.
$$

For odd $L$ the bound is $(L-3)/2$. For even $L$ it is $(L-2)/2$ starting with a minus sign and $(L-4)/2$ starting with a plus sign, by counting the possible starts of $-+-+$. The last sign of each string equals the first sign of the next, so the total number of candidates is at least $m-3E/2$.

The four labels at a candidate alternate, so none of the $E$ forced defects occurs there. Each of the remaining $D-E$ defective lists removes at most one candidate. This leaves at least $m-D-E/2$ pins with $M_{m-1}$, in at most $E+(D-E)=D$ sequences spaced by two, since each removal splits at most one sequence. Each sequence has length at most one by the two-pin criterion. Therefore

$$
 m\le 2D+E/2\le 5D/2 .
$$

When $E=0$, all labels alternate. There are $m$ candidates in one cyclic sequence, so $D=0$ is impossible by the criterion. Removing candidates at the $D$ defects leaves at least $m-D$ candidates in at most $D$ sequences. Thus $m\le2D$ in this case. This completes the count.
