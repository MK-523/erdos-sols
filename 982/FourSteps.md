# Two pins up to four steps apart

**Proposition.** Let $v_0,\ldots,v_{2m-1}$ be a strictly convex polygon in counterclockwise order, with $m\ge7$. Say a pin is *monotone* if each of its two directed distance lists increases strictly through the first $m-1$ entries. If two monotone pins have cyclic separation at most four, some vertex determines at least $m$ different distances.

The argument below strengthens the opposite-rank bound in [TwoPins.md](TwoPins.md). The new part uses planar geometry in addition to the strict quadrilateral inequalities.

Assume that every pin determines fewer than $m$ different distances. At a monotone pin $v_0$, both lists through step $m-1$ must agree entry by entry. Write their values as $D_1<\cdots<D_{m-1}$. The distance to $v_m$ occurs on this list. The argument of [TwoPins.md](TwoPins.md) proves that its rank is at most $m-3$. We shall prove that it is at most $m-4$.

## Seven targets

Suppose the rank is $m-3$. Write $A,B,C,D,E,F,G$ for the vertices with indices $m-3,\ldots,m+3$, and take $v_0$ as origin. Let $p_i$ denote the position vector of $v_i$, with subscripts read modulo $2m$. Identify targets with their vectors. Put

$$
 R=|A|=|D|=|G|,\qquad
 s=(|B|^2-R^2)/2=(|F|^2-R^2)/2,\qquad
 t=(|C|^2-R^2)/2=(|E|^2-R^2)/2.
$$

Then $0<s<t$.

For $i=0,1,2,3$ record the seven distance ranks at $p_i$ starting at rank zero among these seven targets. The row at $p_0$ is $(0,1,2,0,2,1,0)$. Each weak increase between two targets becomes a strict increase at the next pin. Indeed for $p_i,p_{i+1},X,Y$ in that order the strict quadrilateral inequality gives

$$
 |p_{i+1}-Y|-|p_{i+1}-X|>|p_i-Y|-|p_i-X|.
$$

Thus for $i=1,2,3$ the first target $A$ has the smallest distance among the seven. The $m-4-i$ targets from $v_{i+1}$ through $v_{m-4}$ have strictly increasing distances below $|p_i-A|$, by the same propagation. There are consequently at most $i+3$ ranks among the seven.

These rules leave just the following two possibilities. Call them type 2 and type 3 according to the rank of $F$ at $p_1$.

| Type | Row at $p_1$ | Row at $p_2$ | Row at $p_3$ |
|---|---|---|---|
| 2 | 0121322 | 0122434 | 0123445 |
| 3 | 0121332 | 0122343 | 0123455 |

Here is a direct enumeration. The row at $p_1$ must have the form $012d3fg$, where $1\le d<g\le3$ and $2\le f\le3$. The following table counts all extensions, even allowing skipped ranks.

| $(d,f,g)$ | Possible rows at $p_2$ | Extensions through $p_3$ |
|---|---|---:|
| $(1,2,2)$ | 0122334, 0122434 | 1 |
| $(1,2,3)$ | 0122334 | 0 |
| $(1,3,2)$ | 0122343, 0122344 | 1 |
| $(1,3,3)$ | none | 0 |
| $(2,2,3)$ | none | 0 |
| $(2,3,3)$ | none | 0 |

To check the table, given row $a$ fill row $b$ at pin $i$ from left to right. At position $j$ use all integers in

$$
 \left[\max\big(\{0\}\cup\{1+b_k:k<j,\ a_k\le a_j\}\big),\ i+2\right].
$$

Reading the polygon in reverse gives the same two possibilities at $p_{-1},p_{-2},p_{-3}$ with targets reversed. The two types need not initially be the same.

## Two projection identities

For any pin $p$ seeing $X,Y$ at equal distance,

$$
 p\cdot(X-Y)=(|X|^2-|Y|^2)/2.
$$

Write

$$
 h=B-F,\qquad k=C-E,\qquad l=D-G,\qquad r=A-D,\qquad
 Q=k-l,\qquad W=k-r.
$$

In both types the second row has the ties $C=D$ and $E=G$ in distance. Thus

$$
 p_2\cdot(C-D)=p_2\cdot(E-G)=t,\qquad p_2\cdot Q=0.
$$

Also $p_1\cdot Q>0$. Indeed

$$
 t\,p_1\cdot Q
 =\det(p_1,p_2)\det(C-D,E-G)>0.
$$

The first determinant is positive by convexity. For the second, the rays from $p_2$ to $C,D,E,G$ advance in order through an angle of less than $\pi$. The tied pairs $C,D$ and $E,G$ each have equal radii around $p_2$. Thus the directions of $D-C$ and $G-E$ are the respective angular midpoints plus $\pi/2$. Their ordered difference lies in $(0,\pi)$, proving the sign.

The rays from the origin through $p_1,p_2,p_{-2},p_{-1}$ are ordered in an angular interval of width less than $\pi$. Hence $p_{-1}\cdot Q<0$. Reversing the argument exchanges $Q$ with $-W$, giving

$$
 p_1\cdot Q>0,\quad p_{-1}\cdot Q<0,\qquad
 p_1\cdot W>0,\quad p_{-1}\cdot W<0. \tag{1}
$$

## Type 3 cannot occur

Set $Z=h-l-r=(B-A)-(F-G)$. In type 3 the ties at $p_1$ give

$$
 p_1\cdot(B-D)=s,\qquad p_1\cdot(E-F)=t-s,\qquad p_1\cdot(C-G)=t.
$$

Adding the first two and subtracting the third gives $p_1\cdot(h-k-l)=0$. Thus $p_1\cdot Z=p_1\cdot W>0$. The tie $F=G$ at $p_3$ gives $p_3\cdot(F-G)=s$. The third row shows $p_3$ is strictly closer to $A$ than to $B$. Thus $p_3\cdot(B-A)<s$ and $p_3\cdot Z<0$.

For comparison, in type 2 the ties $B=D$ and $F=G$ at $p_1$ give $p_1\cdot(h-l)=0$, so $p_1\cdot Z=-p_1\cdot r<0$. Here $p_1\cdot r>0$ follows by propagating the tie between $A$ and $D$ at the origin.

Under reversal, $Z$ becomes $-Z$. If type 3 occurs in either direction, reverse if necessary so it occurs in the forward direction. The signs of the dot product with $Z$ at $p_1,p_3$ are then $+,-$. In the backward direction, type 2 gives a positive sign at $p_{-1}$ and type 3 gives a positive sign at $p_{-3}$. Either way we have signs $+,-,+$ on successive rays of an angular interval of width less than $\pi$. A linear functional cannot do this.

## Type 2 in both directions is impossible

Now $p_1\cdot(h-l)=0$ and $p_{-1}\cdot(h-r)=0$. By (1),

$$
 p_1\cdot(k-h)>0,\qquad p_{-1}\cdot(k-h)<0.
$$

Take the horizontal axis in the direction of $p_1-p_{-1}$, with the positive vertical axis chosen toward the interior of the angle at the origin. Since $|p_1|=|p_{-1}|=D_1$, the vertical axis bisects the angle at the origin. The target rays therefore have increasing polar angles in $(0,\pi)$. Denote horizontal coordinate by $x$. Then $x(k)>x(h)$.

We have $x(A)>x(B)$. In fact $p_{-1}\cdot(B-A)=s$ from the reversed type 2 tie, whereas $p_1\cdot(B-A)<s$ since $p_1$ is closer to $A$ than to $B$ by the first row.

It follows that $x(B)>x(C)$. If $x(B)\le0$, this follows because $|C|>|B|$ and the ray of $C$ has larger polar angle in $(0,\pi)$ than the ray of $B$. If $x(B)>0$ and $x(C)\ge x(B)$, the chord $AC$ meets the segment from the origin to $B$ in its interior by strict convexity. At the crossing, the chord has horizontal coordinate strictly greater than $x(B)$, impossible on that segment.

Applying the same argument with the labeling reversed and horizontal coordinate negated gives $x(E)>x(F)$. Hence $x(k)=x(C)-x(E)<x(B)-x(F)=x(h)$, a contradiction. This completes the opposite-rank bound.

## Conclusion

For two monotone pins at cyclic separation $j\le4$, take the quadrilateral on the pins and their two index-opposite vertices. Its diagonals are precisely the opposite distances. The pair of sides joining each pin to the other pin's opposite vertex has ranks $m-j\ge m-4$ at both pins. The diagonal sum must strictly exceed the sum of these two sides, contrary to the opposite-rank bound.
