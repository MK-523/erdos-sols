# A hand calculation at 22 vertices

**Proposition.** In a strictly convex planar 22-gon some vertex sees at least ten distinct positive distances. The target of [Erdős 982](https://www.erdosproblems.com/982) here is eleven. The [general estimate](Piecewise.md) by itself gives only nine.

This proof does not require the rectangle calculation. We use [Yüksel's bisector count](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md) §§1–2, its chord geometry and the observation at the end of §5.2. The needed facts are also stated in §§1–3 of [the general proof](Piecewise.md). Counts in this note are integers.

Assume that every vertex sees at most nine distances. Use the acute triangle of contacts of the smallest enclosing circle, labelled in decreasing angle order $X,Y,Z$. Antipodal contacts would give an arc of at least eleven edges with strictly increasing distances from its endpoint. On each of the three arcs between consecutive contacts the distance from either endpoint increases strictly. Each arc therefore has at most nine edges.

## The charge at a contact

At a contact $S$ let $b_S$ denote its triangle altitude. The near vertices lie at distance less than $b_S$ from $S$, including $S$. The other vertices are outside. The near set consists of $S$ and two initial segments of the adjacent arcs, called arms. Suppose the arms have lengths $t,s$ excluding $S$, so $B=21-t-s$ vertices are outside. Both lengths are at most eight since the next contact is outside. For each near row $i$ use a lower bound $p_i$ on the number of distinct positive lengths absent from all its outside targets. At $S$ use $p_0=\max(t,s)$, and at position $i$ on the first arm use $p_i=t-i$ from the forward near lengths. The other arm is analogous. A larger valid bound can replace either baseline.

Put $C(p)=\sum_{j\ge1}(B-j(9-p))_+$. A value $p\ge9$ already gives a contradiction. The slack

$$
 \binom B2-(B-9)_+(B-10)_+
 -\sum_{\text{near rows }i} C(p_i)
 -\sum_{\text{near edges }ij}(B+1-18+p_i+p_j)_+
 \tag{1}
$$

must be nonnegative. Here near edges include the two edges out of $S$ when those arms are present. The central row is counted once. Indeed, there are at most $9-p_i$ distance classes among the outside targets of row $i$. Summing $(r-j)_+$ over $j\ge1$ gives $\binom r2$ for a class of size $r$, proving the charge $C(p_i)$. Open edges give the strict reversals in the last sum. The outside observers give the product term by charging later and earlier ties separately. The bisector budget is one per outside pair. All these charges are disjoint by the cited count.

Here is the full small table used below. Every entry is the slack from (1), in increasing order of $s$ over the indicated range. All unspecified entries of $p$ retain their baseline. Primes distinguish the second arm.

| $t$ | $s$ | Additional lower bounds | Slacks |
| --- | --- | --- | --- |
| 5 | 0 through 5 | None | $-24,-20,-14,-10,-6,-7$ |
| 6 | 0 through 6 | None | $-50,-42,-33,-24,-19,-14,-13$ |
| 7 | 0 through 7 | None | $-86,-73,-57,-46,-35,-27,-20,-18$ |
| 8 | 0 through 8 | None | $-155,-129,-106,-84,-66,-50,-38,-27,-22$ |
| 3 | 0 through 4 | $p_i\ge i$ for $1\le i\le3$ | $-2,-3,-1,-1,-6$ |
| 4 | 0 through 4 | $p_i\ge i$ for $1\le i\le3$ | $-14,-12,-7,-3,-3$ |
| 4 | 0 through 4 | $p_2=4$ | $-16,-13,-9,-7,-7$ |
| 3 | 2 through 4 | $p_2=3,\ p'_2=s$ | $-2,-5,-13$ |
| 4 | 4 | None | $1$ |

For example, for the last row $B=13$. The outside charge is 12. The central charge is 11, and each arm contributes vertex charges $8,6,5,4$ and edge charges $3,1,0,0$. This leaves $78-12-11-2(23+4)=1$.

## Restricting the arms

The first four rows of the table, with the longer arm placed first, bound every arm by four. No arm can have three vertices within half the altitude. Otherwise their backward lengths are protected since these lengths are at most the distance to $S$, and outside targets are strictly farther. This contradicts the next two rows.

Write $(a,b),(c,d),(e,f)$ for the near arm lengths of $X,Y,Z$ toward $(Y,Z),(X,Z),(X,Y)$ respectively. Write $j,k,h$ for the numbers shared on $XY,XZ,YZ$. Every vertex is near one or two supports. Put

$$
 x=a-j,\qquad y=b-k,\qquad u=c-j,\qquad v=d-h .
$$

These are the exclusive lengths on those four arms. Counting the nineteen noncontact vertices by arcs gives

$$
 19=x+c+y+v+e+f=a+u+y+v+e+f . \tag{2}
$$

The exclusive vertices at $X$ lie within $b_X/3$, and those on $YX$ at $Y$ lie within $b_Y/2$, by the cited geometry. Thus $x,y,u\le2$. The first equality in (2) forces $v\ge3$. Since the half-altitude count on $YZ$ is at most two, some exclusive vertex there is at distance at least $b_Y/2$ from $Y$. This is the long $Y$ case of [§3](Piecewise.md#geometry-of-the-three-cases), so each exclusive vertex at $X$ has radius less than $b_X/9$.

On either arm at $X$ with two exclusive vertices, its second vertex has two distinct backward distances below $b_X/4$. Any later near vertex on that arm has radius at least $b_X/2$ by the half-altitude count. Its distance from the second vertex therefore exceeds $b_X/4$. All forward near distances on that arm are distinct and protected. Thus at that second vertex we may take $p_2$ equal to the entire arm length.

The second equality in (2) forces $a\ge3$. If $x=2$, the seventh table row rules out $a=4$, so $a=3$. Equality in $19\le a+2+2+4+4+4$ then forces $y=2$. Both arms have the improved second row, contradicting the eighth table row. Consequently $x\le1$. The first equality in (2) now forces

$$
 x=1,\qquad y=2,\qquad c=d=e=f=4,\qquad h=0.
$$

## The outside charge

At $Y$ the last table row leaves only one unit of slack. List its thirteen outside vertices in order from the $YX$ side through $X$ toward $Z$. Before $X$ there is just one vertex, since $x=1$. The second exclusive vertex on $XZ$ is therefore observer four. Its nine later targets all have radius at least $b_X/2$ from $X$. Indeed the first two vertices on $XZ$ already exhaust the half-altitude allowance, and the vertices outside both near arms at $X$ have radius at least $b_X$.

The observer has two distinct backward lengths below $b_X/4$, absent from the nine later targets. Thus it sees at most seven lengths among those targets, yielding at least two tied pairs. Its original later charge was $(13-4-9)_+=0$. These two additional charges exceed the remaining slack of one. This contradiction proves the proposition. $\square$
