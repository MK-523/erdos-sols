# Robustness of the binary cut test

Let $P$ be a smallest counterexample to the unpinned half bound, with no collinear triple. It has even size $n$ since removing any point from an odd counterexample preserves the violation. Removing a point from this even counterexample and using minimality gives $D(P)=n/2-1$.

**Claim.** For each partition $P=A\sqcup B$ into nonempty parts, at least two distances occur both inside a part and across the partition. Equivalently, the binary linear system of the cut test still has rank $n-1$ after all comparisons involving any one prescribed length are removed.

Write $a=|A|\ge b=|B|$. Write $u$ for the size of the union of the two internal distance palettes, $v$ for the size of the crossing palette, and $h$ for their overlap. Suppose $h\le1$, so $u+v\le n/2$. By minimality, $u\ge\lfloor a/2\rfloor$.

For any target subset $Y$, let $T(P,Y)$ sum the number of distinct positive distances to $Y$ over pins in $P$. The number $I(P,Y)$ of isosceles triangles counted by a pin and an unordered pair of distinct targets is at most $|Y|(|Y|-1)$, since each perpendicular bisector contains at most two pins. A class of $j\ge1$ targets gives $\binom j2\ge j-1$ such triangles, with equality exactly for $j=1,2$. Consequently

$$
 ab\le T(P,B)\le av+bu\le an/2-(a-b)u. \tag{1}
$$

## Unequal parts

Suppose $a>b$. Equation (1) gives $u\le a/2$, hence $u=\lfloor a/2\rfloor$ and $v\le\lceil b/2\rceil$.

If $a$ is even, then so is $b$. Equality holds in (1), $v=b/2$, and every pin in $A$ sees all $v$ crossing distances to $B$, each exactly twice. Thus $\sum_{y\in B}|x-y|^2$ is constant over $x\in A$. By expanding about the centroid of $B$, all of $A$ lies on a circle centered there. Some point of $B$ differs from this centroid since $b\ge2$. That point sees at least $a/2$ distances to $A$ by circle intersection, contradicting $v=b/2$.

Suppose $a$ is odd. Each pin in $A$ sees at most $(a-1)/2$ distances within $A$, so contributes at least $(a-1)/2$ isosceles triangles with targets in $A$. Each pin in $B$ sees at most $(b+1)/2$ distances to $A$. By Cauchy–Schwarz its class sizes have sum of squares at least $2a^2/(b+1)$. Hence

$$
 a(a-1)\ge I(P,A)\ge \frac{a(a-1)}2+\frac{ab}2\left(\frac{2a}{b+1}-1\right).
$$

After clearing denominators this says $(b-1)(a-b-1)\le0$. The positive even difference $a-b$ forces $b=1$. Now $v=1$, so $A$ lies on a circle centered at the one point of $B$. Its set of angular differences has at most $2u+1=a$ members and is therefore a subgroup of order $a$ (all translates by negatives of members of the angular set coincide). A chord equal to the radius would require a ratio of order six, impossible for odd $a$. Thus $D(P)=u+1=n/2$.

## Equal parts

Suppose $a=b$. Equality holds in (1) and also after interchanging $A,B$. Thus $u+v=a$, all pins see all applicable internal and crossing distances, and each class within either target part has size at most two. This forces $u=\lfloor a/2\rfloor$ and $v=\lceil a/2\rceil$.

For odd $a$, all internal distances occur twice at every pin. Hence each part is concyclic by the sum-of-squares argument, this time using its own centroid. Each part is a regular $a$-gon by the angular-difference argument above.

For even $a$, all crossing distances occur twice at every pin. Thus both parts are concyclic by the same centroid argument used for unequal even parts. The case $a=2$ would require four equidistant points, impossible in the plane, so take $a\ge4$. For the direction set $S$ of either part about its circle center, $|S-S|\le2u+1=a+1$. For $d=s_1-s_2\in S-S$, the sets $S-s_1,S-s_2$ are both in $S-S$, so $|S\cap(S+d)|\ge a-1$. For $d,e\in S-S$ the sets $S\cap(S+d)$ and $S\cap(S+e)$ intersect, proving $d-e\in S-S$. It follows that $S$ is a full regular $a$-gon or is obtained by deleting one vertex of a regular $(a+1)$-gon.

The latter possibility is impossible. Every noncentral opposite pin sees the vertices in equal-distance pairs, so reflection in the line from the center to the pin preserves this set of vertices. A regular polygon with one vertex removed has only one reflection axis through its center. Indeed reflection in any such axis carrying one vertex to another preserves the full regular polygon, and must therefore fix the missing vertex. All opposite pins, including a possible central pin, would lie on this one axis, contradicting no three collinear.

Thus both parts are regular $a$-gons. They have identical radii since their internal palettes coincide, hence they have equal side lengths. Denote the common radius by $R$. For even $a$ the centers coincide because each regular polygon's centroid is its center and its circumcenter is already known to be the opposite centroid.

For odd $a\ge3$ no opposite pin can be at the center since its class would have size $a$. From each $x\in A$ the distances to $B$ occur twice except for one singleton. Reflection in the radial line through $x$ preserves $B$, so its singleton is the unique vertex on that line. Let $s$ be the signed radial coordinate of $x$ about the center of $B$, taking the singleton's direction as positive. Then

$$
 a(s^2+R^2)+(s-R)^2=2\sum_{d\text{ crossing}} d^2 .
$$

This is a fixed quadratic in $s$. Thus $A$ lies on at most two circles around the center of $B$. If $a\ge5$, intersection with the circumcircle of $A$ forces the centers to agree.

When $a=3$, divide lengths by $R$ and write $w=s/R$. The two crossing squared distances are $(w-1)^2$ and $w^2+w+1$. Their fixed palette contains the internal squared side length $3$ because $h=1$. This gives $w\in\{1+\sqrt3,1-\sqrt3,-2\}$, excluding $w=1$ since the parts are disjoint. The other squared value is respectively $6+3\sqrt3,6-3\sqrt3,9$. These are distinct, so $w$ is fixed, giving concentricity in this case too.

Finally, two disjoint concentric regular $a$-gons on the same circle would have their union of $2a$ points on one circle, which determines at least $a$ distances by considering any pin. This contradicts $D(P)=a-1$ and completes the proof.

## A further condition using mixed distances at individual pins

For any $n$-point set with no collinear triple, let $Z$ count the pairs $(p,d)$ with $d>0$ realized from $p$ to both $A$ and $B$. The integer inequality $\binom j2\ge 2j-3$ for every positive $j$ gives

$$
 T(P,A)\ge\frac{a(2n-a-1)}3.
$$

Combining this with $T(P,B)\ge ab$ yields

$$
 \sum_{p\in P}D_P(p)=T(P,A)+T(P,B)-Z
 \ge \frac{a(5n-4a-1)}3-Z.
$$

In particular every counterexample even to the pinned half bound must satisfy

$$
 Z\ge \frac{a(5n-4a-1)}3-n\big(\lfloor n/2\rfloor-1\big)
$$

for every cut. For $a$ a nearest integer to $(5n-1)/8$, the right side is at least $(5n-1)^2/48-1/3-n(\lfloor n/2\rfloor-1)$, of order $n^2/48$.

As a consequence, the graph joining pairs of targets with some equidistant pin must have a connected component larger than $3n/4$. Otherwise one can take a union of components of size between $n/4$ and $3n/4$, using a single such component if available or adding small components until reaching $n/4$. For this cut $Z=0$, whereas the lower bound is positive throughout $n/2\le a\le3n/4$ by concavity and its endpoint values.
