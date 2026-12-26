# A five-pin criterion and a count of early decreases

Let $v_i$ be the counterclockwise vertices of a strictly convex $2m$-gon with indices taken modulo $2m$, where $m\ge5$. At $v_i$ the two directed lists are the distances to $v_{i+k}$ and to $v_{i-k}$ respectively for $k=1,\ldots,m$. Write $M_s$ when each list increases strictly through its first $s$ entries.

**Local criterion.** Suppose $v_i,v_{i+2},v_{i+4}$ satisfy $M_{m-1}$ and $v_{i+1},v_{i+3}$ satisfy $M_{m-2}$. Then some vertex determines at least $m$ different distances.

**Counting consequence.** If every vertex determines fewer than $m$ distances, at least $\lceil 2m/7\rceil$ of the $4m$ directed lists fail to increase strictly through their first $m-2$ entries. In particular, a counterexample with 22 vertices requires at least four different directed lists with a weak decrease among their first nine entries.

## Five pins give distance symmetries

Relabel so that $i=0$. Suppose the hypotheses of the local criterion hold but every vertex determines at most $m-1$ distances. At each of $v_0,v_2,v_4$ the two strictly increasing lists of length $m-1$ must agree entry by entry. Thus

$$
 |v_j-v_{j-k}|=|v_j-v_{j+k}|\quad (j=0,2,4,\quad 1\le k\le m-1). \tag{1}
$$

We claim that (1) also holds for $j=1,3$ through $k=m-2$. Fix either such $j$, write $t=j+m$, and observe that

$$
 |v_j-v_t|>\max(|v_j-v_{t-2}|,|v_j-v_{t+2}|). \tag{2}
$$

Indeed, by (1) at $v_{j-1}$ with $k=m-1$, the perpendicular bisector of $v_{t-2}v_t$ passes through $v_{j-1}$. Its other boundary intersection lies on the arc from $v_{t-2}$ to $v_t$ through $v_{t-1}$, since the endpoints are on opposite sides of the line. Hence $v_j$ is strictly on the same side as $v_{t-2}$ by cyclic order. This proves the first comparison. Use $v_{j+1}$ and the chord $v_tv_{t+2}$ for the second.

The last entries of the two strictly increasing lists of length $m-2$ at $v_j$ are the distances to $v_{t-2},v_{t+2}$. By (2) the opposite distance adds a value outside both lists, leaving at most $m-2$ values for their union. The lists therefore agree entry by entry, as claimed.

## The symmetries determine all but one vertex

The six edges of the chain $v_{-1},v_0,\ldots,v_5$ have equal lengths by (1) and its extension. Using the two-step chords at $v_1,v_2,v_3$ shows by the cosine rule that the five exterior turns at $v_0,\ldots,v_4$ alternate between two values.

Extend this chain to a doubly infinite chain $X_j$ with the same side length and the same alternating turns. Its shift by two is a direct isometry, since the directions of corresponding edges differ by the sum of the two turns. The lengths $|X_j-X_{j\pm k}|$ agree for all $j,k$, since the turns on the two sides of $X_j$ are mirror sequences. Equivalently, reflection across the angle bisector at $X_j$ carries each successive edge on one side to its partner on the other.

We prove $X_j=v_j$ on increasingly large index intervals. Suppose equality holds for $-h\le j\le h+4$, where $1\le h\le m-4$. This starts at $h=1$.

* The distances from $v_{-h-1}$ to $v_0,v_1$ agree with those predicted for $X_{-h-1}$, by (1) and its extension using partners $v_{h+1},v_{h+3}$ respectively. Both points lie strictly to the left of the directed line $v_0v_1$. For the predicted point this follows by shifting the triple of indices $(-h-1,0,1)$ by two to $(1-h,2,3)$ in the known interval. The latter triple is in positive cyclic order, with distinct entries modulo $2m$.
* Likewise the distances from $v_{h+5}$ to $v_3,v_4$ use partners $v_{1-h},v_{3-h}$. The corresponding triple $(3,4,h+5)$ shifts back by two to $(1,2,h+3)$, again in positive cyclic order in the known interval.

All offsets used are at most $h+2\le m-2$. Two distances to distinct centers determine at most one point in a specified open half-plane bounded by the line of centers. This extends equality by one index at both ends. We obtain

$$
 X_j=v_j\qquad (-m+3\le j\le m+1).
$$

This covers all vertices except $v_{m+2}$.

## One equality fixes the angle

Write $2\alpha$ for the sum of two consecutive exterior turns of the chain. Among the internal vertices of the known chain are $m-2$ disjoint pairs of consecutive turns, so $0<2(m-2)\alpha<2\pi$ by strict convexity of the original polygon. In particular $0<\alpha<\pi/2$. The shift by two is a rotation by $2\alpha$ about some point $O$. The even and odd points of $X$ have constant radii $R,S$ respectively about $O$.

Every $X_{j+1}$ lies on the perpendicular bisector of $X_jX_{j+2}$, on the side of that chord away from $O$. Indeed $O$ lies to the left of the directed chord since $0<2\alpha<\pi$, while $X_{j+1}$ lies to its right by the positive turn. Thus the angles about $O$ advance by exactly $\alpha$ at each step. Also $S>R\cos\alpha$ and $R>S\cos\alpha$.

By (1) at $v_0$ with $k=m-1$ and periodicity of the original vertices,

$$
 |X_0-X_{m-1}|=|X_0-X_{m+1}|.
$$

Since the two targets have the same radius this gives $\cos((m-1)\alpha)=\cos((m+1)\alpha)$, hence $\sin(m\alpha)\sin\alpha=0$. But $0<m\alpha<m\pi/(m-2)<2\pi$, so $\alpha=\pi/m$.

Choose $p$ from $v_0,v_1$ so that the vertex indexed $m$ steps ahead has the larger of the two radii, choosing either in a tie. All $m$ forward targets are in the known chain. The final one lies exactly on the antipodal ray and is strictly farther from $p$ than all preceding ones.

If $p=v_0$, the first $m-1$ distances already increase strictly. For $p=v_1$ it remains to check the change from step $m-2$ to step $m-1$. Set $c=\cos\alpha$, scale the radius of the final target to $1$, and call the other radius $b$, so $b>c$. When $m$ is even the change in squared distance is

$$
 1+b^2+2bc-4c^2>1-c^2>0.
$$

When $m$ is odd it is

$$
 b^2-1+2b(bc-\cos(2\alpha))>(2c-1)(1-c^2)>0,
$$

since $bc-\cos(2\alpha)>1-c^2$. In either case $p$ has $m$ distinct distances, proving the local criterion.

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

At every candidate and every pin between consecutive candidates of a single sequence, the four labels at $t-2,\ldots,t+1$ alternate. Hence none of the $E$ forced defects occurs there. Each of the remaining $D-E$ defective lists can remove at most one candidate or break the link between two consecutive candidates, increasing the number of sequences by at most one. After all removals and breaks at least $m-D-E/2$ candidates remain in at most $D$ sequences. Each sequence has length at most two by the local criterion. Therefore

$$
 m\le 3D+E/2\le 7D/2 .
$$

When $E=0$, all labels alternate. There are $m$ candidates in one cyclic sequence, so $D=0$ is impossible by the local criterion. Breaking links or removing candidates at the $D$ defects leaves at least $m-D$ candidates in at most $D$ sequences. Thus $m\le3D$ in this case. This completes the count.
