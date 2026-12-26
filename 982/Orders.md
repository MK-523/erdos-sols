# Integer improvements at selected orders

Let $D$ be the largest number of distinct positive distances seen from a vertex of a strictly convex planar $n$-gon. This note gives the following proposed lower bounds. The third column evaluates the [general estimate](Piecewise.md) at the same orders. The proof below uses only the geometric and counting inputs, so an error in the continuous optimization in that proof would not by itself affect this calculation.

| $n$ | Integer lower bound | $\lceil .4157n-1/4\rceil$ | Conjectured $\lfloor n/2\rfloor$ |
| ---: | ---: | ---: | ---: |
| 22 | 10 | 9 | 11 |
| 24 | 11 | 10 | 12 |
| 27 | 12 | 11 | 13 |
| 34 | 15 | 14 | 17 |
| 39 | 17 | 16 | 19 |
| 46 | 20 | 19 | 23 |
| 51 | 22 | 21 | 25 |
| 58 | 25 | 24 | 29 |
| 63 | 27 | 26 | 31 |
| 75 | 32 | 31 | 37 |
| 87 | 37 | 36 | 43 |
| 92 | 39 | 38 | 46 |
| 104 | 44 | 43 | 52 |
| 116 | 49 | 48 | 58 |
| 128 | 54 | 53 | 64 |

There is also a [short hand proof at order 22](TwentyTwo.md). To replay the certificates, run `python3 -B checkOrders.py` with Python 3.9 or later and assertions enabled. Order 24 and the [restricted test for order 26](TwentyFour.md#5-extension-to-a-restricted-class-at-order-26) also require Node.js for [the rank calculation](TwentyFour.md), which justifies the additional three units of charge and two excluded profiles used at each order. The order-26 test asserts only that at least twelve distances occur if at least two contact arcs have at least ten edges each. The [checker](checkOrders.py) uses integers throughout.

## Geometry and notation

Assume $D\le K$, with $K$ the entry in the third column. We use [Yüksel's bisector proof](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md) §§1–3 and the observation at the end of §5.2. The contact geometry and the additional radius cutoffs used below are given in [§3 of the general proof](Piecewise.md#geometry-of-the-three-cases).

Use three contacts of the smallest enclosing circle forming an acute triangle, in decreasing angle order $X,Y,Z$. A pair of antipodal contacts already gives an arc with at least $\lceil n/2\rceil$ edges and strictly increasing distances from its endpoint. For the acute case the three arcs between contacts have at most $K$ edges each. For a contact $S$ call a vertex near if its distance to $S$ is less than the altitude $b_S$, and outside otherwise. Each near set consists of the contact itself and two initial segments of adjacent arcs. Each vertex is near one or two contacts, and exclusive means near just one.

Use integer lengths, excluding the contact itself. Let the arms at $X,Y,Z$ have lengths $(a,b),(c,d),(e,f)$ respectively, toward $(Y,Z),(X,Z),(X,Y)$. Write $j,k,h$ for the overlap counts on $XY,XZ,YZ$, and put

$$
 v=a-j,\quad V=b-k,\quad Y_0=1+c+d,\quad Z_0=1+e+f.
$$

Counting the vertices gives

$$
 h=1+v+V+Y_0+Z_0-n .
$$

The arc lengths are $1+v+c,1+V+e,1+d+f-h$, and the six near arm lengths are in $[0,K-1]$ since the next contact is outside. Write $w,W$ for the two arm lengths within radius $b_X/3$ of $X$ using a strict inequality. The exclusive block is contained in the radius block, so $v\le w\le a$ and $V\le W\le b$.

## The integer budget

At a support having $B$ outside vertices, let $p_i$ be a lower bound on its $i$th near row's protected lengths, meaning distinct positive distances missing from all the outside targets in that row. Each row has at most $K-p_i$ outside distance classes. Each of the three supports has $B>0$ here, so a feasible row has $p_i\le K-1$. The minimum number of equal pairs among those targets is bounded below by

$$
 C_B(p_i)=\sum_{m\ge1}(B-m(K-p_i))_+
 = Bq-(K-p_i)q(q+1)/2,\quad q=\lfloor B/(K-p_i)\rfloor .
$$

Indeed $\binom r2=\sum_{m\ge1}(r-m)_+$ for each class size $r$. Consecutive near rows $i,i'$ contribute at least $(B+1-2K+p_i+p_{i'})_+$ strict order reversals in the open edge. Each outside observer of index $i$ contributes at least $(B-i-K)_+$ pairs among later targets and the corresponding number among earlier ones. The bisector count bounds the sum by $\binom B2$. Thus the following excess is nonpositive.

$$
 \sum_i C_B(p_i)+\sum_{ii'}(B+1-2K+p_i+p_{i'})_+
 +(B-K)_+(B-K-1)_+ -\binom B2 . \tag{1}
$$

The first two sums are over near vertices and internal edges of the near path, respectively. Use the longer arm length at the central vertex and $t-i$ at position $i$ on an arm of length $t$ from the protected forward lengths. Take the maximum with every applicable alternative below.

## The cost of assigning cross chords

Consider a block at $X$ with $u$ initial noncentral vertices on one arm and $U$ on the other, inside the radius block. Apply the chord assignment of the cited §3.1. Each row $i\le u$ receives its $i$ backward lengths, and may receive up to $U$ distinct additional lengths from cross chords. The analogous statement holds on the other arm. In a test where $t-r$ further lengths are available disjointly in each such row, the lower bound is at least $s_i=i+t-r$ before the cross chords. For the plain block use $r=t$.

All $uU$ cross chords have to be assigned. Of the assignments in a row, at most $\min(U,p_i-s_i)$ cost no increase in the protected count. Subtract that many slots for each row on both arms. The remaining number of assignments forces at least as many unit increases above the initial $p_i$.

For each row form a list of possible increments $p\to p+1$ starting at $p_i$ and ending at $\min(K-1,s_i+U)$. Put a price on each increment. Start with $C_B(p+1)-C_B(p)$ and add one for each incident near edge for which

$$
 B+1-2K+p+p_{i'}\ge0
$$

using the original bound at the other endpoint. This gives a valid lower bound on the total extra charge even if both endpoints change. In fact for $f(x)=x_+$ and $\delta,\eta\ge0$,

$$
 f(x+\delta+\eta)-f(x)
 \ge f(x+\delta)-f(x)+f(x+\eta)-f(x).
$$

This follows from convexity. Thus the two one-sided price lists together do not overcharge any edge. If the required number of increments exceeds the number available, discard the case. Otherwise add the required number of cheapest prices to (1). Ignoring assignment consistency and the ordering of increments can only lower this cost. Each block test starts with a fresh copy of (1).

## Which rows receive extra lengths

Call the $Y$ end long if an exclusive point on the arm from $Y$ toward $Z$ has radius at least $b_Y/2$ from $Y$. At $Z$ use three states. In state 1 such a point exists on $ZY$, in state 2 there is one on $ZX$ but none on $ZY$, and in state 0 neither exists. In states 1 and 2 call $Z$ long. An empty exclusive arm cannot supply such a point.

To justify state 2, compare (6) of [the general proof](Piecewise.md) at $Z$ with the two choices of neighbor. For $ZX$ the linear coefficient is at least that for $ZY$, since

$
 \sin Y\cos Y-\sin X\cos X=\cos(X+Y)\sin(Y-X)\ge0 .
$

Here $X\ge Y$ and $X+Y>\pi/2$. The right hand side for $ZX$ is at most that for $ZY$, since $\sin X\ge\sin Y$. Thus a large exclusive radius on $ZX$ gives the very same necessary inequality used for a large radius on $ZY$. Both give the stated bounds for the two arms at $X$.

At $Y$ the first $c-j$ vertices on $YX$ have radius below $b_Y/2$. When $Y$ is short, so do the first $d-h$ on $YZ$. In states 0 and 2 the first $f-h$ on $ZY$ have radius below $b_Z/2$ from $Z$. In state 0 the first $e-k$ on $ZX$ also do. Each of these rows at position $i$ has its $i$ backward lengths protected. They are distinct, at most the observer's radius, and shorter than every length to an outside vertex.

At $X$ test the exclusive block $(v,V)$ and the radius block $(w,W)$ separately, both with the plain assignment rule. In testing the full radius block use the central protected count

$
 p_0=\max(w,W)+\max(a-w,b-W).
$

The two radial intervals below and at or above $b_X/3$ are disjoint. In each interval use the longer of the two lists, both strictly increasing. This improves the center in (1) and both incident edges. Two extra tests are available.

* If $Y$ is long, each exclusive vertex at $X$ has radius below $b_X/9$. All assigned exclusive chords are shorter than $2b_X/9$. In a row on the first exclusive arm, the $a-w$ forward near lengths beyond the radius block are greater than $2b_X/9$ and protected. The other arm gives $b-W$. Thus use the assignment rule again with $r=w,W$ on the respective arms. Also retain the $i$ backward lengths in the remaining rows inside the radius block. These are protected because their radii are below $b_X/3$.
* If only $Z$ is long, exclusive vertices on $XY$ have radius below $b_X/8$, so the $i$ backward lengths and the $a-w$ forward near lengths past the radius block can be used together. On $XZ$ use just the $i$ backward lengths at exclusive rows in addition to the option of using the baseline. This extra test does not require any cross-chord gain.

## Ties at outside observers

Take one fixed chord assignment in the exclusive block at $X$. For the $i$th exclusive vertex on $XZ$ viewed as an outside observer at $Y$, its outside index is $v+1+i$. Write

$$
 B_Y=n-Y_0,\qquad k_Y=B_Y-K-v-1,\qquad
 t_2=\begin{cases}W&Y\text{ long},\\ b&Y\text{ short}.\end{cases}
$$

If $Y$ is long, assigned lengths at the observer are below $2b_X/9$ and all later targets except possibly the next $W-i$ on this arm are farther away. Otherwise all these lengths are below $2b_X/3$ and all later targets except possibly the next $b-i$ are farther away. Indeed the later list stays off the opposite $X$ arm. Ordered forward from this observer the list runs toward $Z$, then along $ZY$.

If the row receives $m_i$ cross chords, at least $2i+m_i-t_2$ of its assigned lengths are absent from later targets, by subtracting $t_2-i$ from $i+m_i$. Thus the later charge improves over $(k_Y-i)_+$ by at least

$$
 2i-t_2-(i-k_Y)_+ + m_i .
$$

A negative lower bound is allowed. Sum the terms other than $m_i$ over the last $r$ exclusive rows of this arm, writing $G_r$ for the result. Include $G_0=0$. On the opposite arm define $I_s$ analogously at $Z$, using $v$ rows, $k_Z=n-Z_0-K-V-1$, and cutoff $w$ if **$Y$ is long**, otherwise $a$. This dependence on $Y$ is because it is the long-$Y$ geometry which guarantees the small radius on both arms.

Let $s_Y,s_Z$ be the unused budgets in (1) after the near-row improvements at the two supports. For all $0\le r\le V,0\le s\le v$ we must have

$$
 G_r\le s_Y,\quad I_s\le s_Z,\quad G_r+I_s+rs\le s_Y+s_Z. \tag{2}
$$

Indeed every cross chord between the two selected suffixes contributes to one of their $m_i$ counts. The two budgets are distinct. This adds no extra charge to the budget at $X$.

The checker repeats the suffix test on the whole radius block, independently of the one on the exclusive block. Use $W$ rows at $Y$ and $w$ at $Z$, always with cutoffs $b,a$, respectively. The initial outside indices are unchanged because the numbers of vertices before $X$ are still $v,V$. These observers remain outside the opposite support by the near-arm description. Their assigned lengths are all below $2b_X/3$, so later targets outside the near set of $X$ cannot realize them.

## Exhaustion and limits

The checker enumerates all arm pairs surviving the baseline (1). Let $H$ be the largest near count among them. Then $v+V\ge n-1-2H$, and for any choice of $v,V$ we must have $Y_0\ge n-1-v-V-H$ and $Z_0\ge n-1-v-V-Y_0$. These bounds explain the loop starts. The checker may rule out a short $Y$ early using $h_{\max}=1+v+V+Y_0+H-n$. Even this largest overlap gives a necessary budget using $\max(0,d-h_{\max})$ backward rows on the second arm. If that fails then a long $Y$ must be possible for at least one block width and its first suffix bound in (2) must hold. Test each possible overlap and arc length, the two states at $Y$ and three at $Z$, and all widths $v\le w\le a,V\le W\le b$. Any feasible configuration would survive (1), the assignment tests and (2), reaching the explicit failure instruction in the checker. None does at the orders listed. This proves the claimed improvements conditional on the stated geometric inputs and the integer replay.

This argument is a relaxation of geometric realizability. For example at order 22 with $K=10$, take $(a,b)=(0,0)$, $(c,d)=(3,2)$, $(e,f)=(7,7)$ and $j=k=h=0$. Take $Y$ short and $Z$ long. There are no noncentral near rows at $X$. The near counts are $1,6,15$, and the arcs have lengths $4,8,10$. The $Y,Z$ slacks are $31,2$, and (2) is vacuous. Hence these particular inequalities alone cannot exclude the last value $K=10$. The scalar data give no construction of a polygon.
