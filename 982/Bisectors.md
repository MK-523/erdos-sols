# A finite obstruction from edge bisectors

Let $v_0,\ldots,v_{2m-1}$ be the counterclockwise vertices of a strictly convex polygon with $m\ge5$. Use periodic indices. Let $v(t)$ interpolate linearly on each unit interval. For the perpendicular bisector of the edge $v_jv_{j+1}$ write $r_j\in(j+1,j+2m)$ for the parameter of its other intersection with the boundary. The bisector cuts the interior of the polygon, and its first boundary intersection is the midpoint of the edge, so $r_j$ exists and is unique.

**Theorem.** Suppose every vertex determines fewer than $m$ different distances to the other vertices. Then either some edge satisfies

$$
 |r_j-(j+m+1/2)|\ge 7/2,
$$

or at least two different edges modulo $2m$ satisfy

$$
 |r_j-(j+m+1/2)|\ge 5/2 .
$$

The second condition means that each of those edges gives a weak distance decrease among the first $m-2$ targets from some pin, in one of the two directions. The first condition gives a weak decrease among the first $m-3$ targets.

## A test in terms of the ordered distances

Say a pin has property $M_k$ when the distances to the first $k$ targets along the boundary increase strictly, separately in both directions.

**Lemma.** Suppose all pins in one parity class $A$ have $M_{m-1}$ with at most one exception. Suppose every pin in the other parity class $B$ has $M_{m-2}$. Then some vertex determines at least $m$ distances.

Assume the contrary. For any pin $v_i$ with $M_{m-1}$, the two lists of $m-1$ strictly increasing distances must agree entry by entry, since their union has size at most $m-1$. Hence

$$
 |v_i-v_{i-k}|=|v_i-v_{i+k}|\qquad(1\le k\le m-1). \tag{1}
$$

We first prove for any $p=v_{t+m}$ in $B$ that

$$
 |p-v_t|>\max(|p-v_{t-2}|,|p-v_{t+2}|).\tag{2}
$$

If $m$ is odd, the vertices of $A$ form a regular $m$-gon. Indeed (1) with $k=2$ equates adjacent side lengths of that $m$-gon at all but at most one vertex, making the lengths equal around the entire cycle. With $k=4$ the two-step chord lengths are equal by the same argument on the cycle advancing two indices in that $m$-gon, since $m$ is odd. The cosine rule gives equal interior angles, proving regularity. The center is interior to the full polygon, so angular order at the center agrees with boundary order. The neighbors of $p$ have angles $\pm\pi/m$ about the ray antipodal to $v_t$. The direction of $p$ lies strictly between them. Thus $v_t$ is uniquely farthest among $A$, giving (2).

If $m$ is even, consider two opposite vertices $v_i,v_{i+m}$ in $A$ that both satisfy (1). Their joining line is the perpendicular bisector of every pair $v_{i-k},v_{i+k}$ for $1\le k\le m-1$, by using offsets $k$ and $m-k$. Reflection in the line acts on the full vertex set as $j\mapsto 2i-j$. There are $m/2\ge3$ possible axes of this kind indexed by $i$ in $A$ modulo $m$, with at most one axis unavailable. Two consecutive axes $i,i+2$ are available, counting cyclically. Composing their reflections gives the shift by four on the indices. This is an isometry of the full vertex set, so the one possible exception to $M_{m-1}$ in $A$ cannot exist. Indeed a single exceptional index would have a distinct exceptional translate.

Now the axis through $v_{t+1}$ and $v_{t+1+m}$ is the perpendicular bisector of $v_tv_{t+2}$. The point $p$ lies strictly on the same side as $v_{t+2}$ by cyclic order and strict convexity. This proves one comparison in (2). The axis through $v_{t-1}$ and $v_{t-1+m}$ proves the other.

By (2), the distances in the two $M_{m-2}$ lists at each $B$ pin can use at most $m-2$ values since the opposite point supplies another. They therefore agree entry by entry. We have (1) for $k=1,2$ at every vertex with at most one exception in $A$.

All sides now have the same length, by following the equalities around the cycle with at most one link removed. The same reasoning on each parity class gives that the two-step chord lengths alternate by parity. Thus the exterior turns alternate by the cosine rule. Each consecutive pair of turns sums to $2\pi/m$, so the shift $v_i\mapsto v_{i+2}$ is a rotation of angle $2\pi/m$. In fact for the linear rotation $U$ of that angle, $v_{i+2}-Uv_i$ is independent of $i$. The two parity classes form concentric regular $m$-gons, offset in angle by $\pi/m$ by equality of consecutive sides. In particular the possible exception in $A$ is removed by the shift by two.

Fix $p=v_{t+m}$ in $B$. Scale the radius of the orbit containing $v_t$ to $1$, let $b$ be the other radius, and set $c=\cos(\pi/m)$. Strict convexity gives $b>c$, since the intervening vertices must lie outside chords of neighboring points of the first orbit. In the forward list at $p$ the difference in squared distances from step $m-2$ to step $m-1$, new minus old, is

$$
 1+b^2+2bc-4c^2>1-c^2>0
$$

when $m$ is even. When $m$ is odd it is

$$
 b^2-1+2b(bc-\cos(2\pi/m))>(2c-1)(1-c^2)>0,
$$

since $bc-\cos(2\pi/m)>1-c^2$. The backward difference is identical. Thus every vertex has $M_{m-1}$. For even $m$, choose a pin on the larger orbit, whose angular antipode is diametrically opposite on the same orbit. For odd $m$, choose a pin on the smaller orbit, whose angular antipode lies on the larger orbit. Either choice gives a unique farthest point at the final step $m$, a contradiction. This proves the lemma.


## From edge bisectors to the lemma

Call a directed list defective if it fails to increase strictly through its first $m-2$ targets. Suppose both alternatives of the theorem fail.

At $p=v_{t+m}$ use the forward and backward lists of $m$ targets ending at $v_t$. Along the open path $j+1<s<j+2m$ the difference $|v(s)-v_j|-|v(s)-v_{j+1}|$ is positive before $r_j$ and negative after. Thus a weak decrease in the forward list across edge $j$ requires $t-m+1\le j\le t-1$ and $r_j\ge t+m$. A weak decrease in the backward list requires $t\le j\le t+m-2$ and $r_j\le t+m$. Among the first $m-2$ targets the forward requirement needs $j\le t-3$ and the backward one needs $j\ge t+2$. Therefore a defective list needs $|r_j-(j+m+1/2)|\ge5/2$. Excluding deviations of at least $7/2$ leaves only $j=t-3$ in the forward case or $j=t+2$ in the backward case. Each such edge can therefore cause at most one directed defect. As at most one edge reaches $5/2$, at most one directed list over all pins is defective.

Label an edge positive if $r_j\ge j+m+1$ and negative if $r_j\le j+m$. These labels are disjoint, with some edges initially possibly unlabeled. If all pins have fewer than $m$ distances then each of their two full lists of $m$ targets must include a weak decrease. At every $t$ without a forward defect, this forces a positive edge in $\{t-2,t-1\}$. At every $t$ without a backward defect, it forces a negative edge in $\{t,t+1\}$. Thus at least $2m-1$ of the $2m$ adjacent edge pairs contain a positive edge, and likewise for negative edges. Each edge is in two such pairs, so at least $m$ edges carry each label. They consequently exhaust the edges in equal numbers. In at least one direction there are no defects, hence every consecutive pair contains that label. It occurs exactly $m$ times, forcing alternation. Shift indices so even edges are positive and odd edges negative.

Take $A$ to consist of pins $v_{t+m}$ with $t$ odd. At such a pin with neither defect, a decrease at step $m-1$ in the forward list would require the odd edge $j=t-2$ to be positive. In the backward list it would require the even edge $j=t+1$ to be negative. Neither is possible, so this pin has $M_{m-1}$. A forward defect needs $j=t-3$ positive, or a backward one $j=t+2$ negative. Either implies $t$ is odd. Thus all $B$ pins have $M_{m-2}$ and all $A$ pins except at most one have $M_{m-1}$. This contradicts the lemma and proves the theorem.

For example, in a counterexample on 22 vertices there must be at least two different directed lists with a weak decrease among the first nine targets.

## Why the existence of decreases alone is insufficient

There are strictly convex 22-gons for which every pin has a strict decrease within the first nine targets in each direction.

Start with an equilateral triangle of side 1 and divide the sides into 7, 7 and 8 equal segments respectively. For each pin and either direction, let $V$ be the next corner strictly ahead, reached after $k$ steps. Let the side being traversed have $a$ segments and the next side have $b$. If $k\ge2$, or $k=1$ and $b=8$, the outgoing step of length $1/b$ past $V$ strictly decreases distance from the pin, since $1/b<k/a$ and the angle at $V$ is $60^\circ$. This step occurs within the first nine targets.

The remaining case has $k=1$ and $b=7$. Use the following corner $W$ instead, reached in eight steps. The projection of the vector from $W$ to the pin onto the outgoing unit direction at $W$ is at least $1/2$, since it ranges from $1/2$ at $V$ to $1$ at the third corner. The outgoing step of length at most $1/7$ therefore strictly decreases the distance.

These finitely many strict inequalities persist after small perturbations of all noncorner subdivision vertices onto shallow circular arcs bulging outward from the three sides. This makes the polygon strictly convex, since its turns are positive on each arc and remain positive at the corners, with simplicity preserved. Further generic perturbation can make all distances at each pin distinct, since each forbidden equality is a nonzero polynomial condition on the vertex coordinates. Thus an argument based solely on the existence of such decreases in every list cannot prove the conjecture.
