# Equality in the cut bound and robustness to deleting distance classes

Let $P=A\sqcup B$ have even size $n\ge4$ with no three collinear, and write $a=|A|\ge b=|B|>0$. Suppose only that $D(A)\ge\lfloor a/2\rfloor$. Let $u$ count the distinct lengths inside either part, taking the union of their palettes. Let $v$ count the crossing lengths. A length used in both ways is counted twice by $u+v$.

**Theorem.** We have $u+v\ge n/2$. Equality holds exactly for the following two configurations with the indicated partitions.

- A regular $(n-1)$-gon and its center, with the center alone in $B$.
- A regular $n$-gon, with $A$ and $B$ the two alternating vertex sets.

In both cases the two palettes are disjoint.

## Counting the two palettes

Let $T(X,Y)$ denote the total number of positive distances from pins in $X$ to targets in $Y$, summed over pins. Write $I(X,Y)$ for the number of pairs of distinct targets in $Y$ equidistant from a pin in $X$, also summed over pins. Since every perpendicular bisector contains at most two pins, $I(P,Y)\le |Y|(|Y|-1)$. For a nonempty class of $s$ targets, $\binom s2\ge s-1$ with equality only for $s=1,2$. Thus

$$
 ab\le T(P,B)\le av+bu. \tag{1}
$$

With $2u\ge a-1$ this yields $u+v\ge (n-1)/2+b/(2a)$ and hence $u+v\ge n/2$.

For another bound, $I(A,A)\ge a(a-1)-au$ gives $I(B,A)\le au$. Each pin in $B$ sees the $a$ targets in at most $v$ classes, so Cauchy–Schwarz gives

$$
 \frac{ab}2\left(\frac av-1\right)\le I(B,A)\le au.
$$

Put $u_0=\lfloor a/2\rfloor$. It follows that

$$
 u+v\ge u+\frac{ab}{b+2u}\ge u_0+\frac{ab}{b+2u_0}. \tag{2}
$$

The second step uses $b+2u\ge n-1>\sqrt{2ab}$ for $n\ge4$, so the function is strictly increasing.

## Unequal parts at equality

Suppose $u+v=n/2$ and $a>b$. For even $a$, the right side of (2) exceeds $n/2$ by $b(a-b)/(2n)$. For odd $a$ it exceeds $n/2$ by $(b-1)(a-b-1)/(2(n-1))$. Since $a-b$ is positive and even, equality requires $b=1$ and $u=u_0$. Then $v=1$, so $A$ lies on a circle about the point of $B$. Its set $S$ of directions has $|S-S|\le 2u+1=a$ in the additive circle group. All translates $S-s$, $s\in S$, therefore equal $S-S$, making $S-S$ a subgroup and $S$ its coset. Thus $A$ is regular. A chord length equal to the radius would require an angular difference of order six, impossible for odd $a$.

## Equal parts at equality

Suppose $u+v=a=b$. There is equality in (1) and also after interchanging the parts. Thus every pin sees all its applicable internal and crossing distances. Each class within each target part has size at most two. As a result $u=\lfloor a/2\rfloor$, $v=\lceil a/2\rceil$.

The case $a=2$ is a square. All four crossing distances agree, so the lines of the two internal segments perpendicularly bisect one another, and the two internal distances agree.

For odd $a\ge3$ each internal distance occurs twice at each pin. The sum of squared distances from a pin to its own part is constant. For a finite set $Y$ with centroid $o_Y$, the identity
$$
 \sum_{y\in Y}|x-y|^2=|Y||x-o_Y|^2+\sum_{y\in Y}|y-o_Y|^2
$$
puts each part on a circle about its own centroid. The angular-difference argument above proves they are regular $a$-gons.

For even $a\ge4$ each crossing distance occurs twice at each pin. The same centroid identity places each part on a circle about the opposite centroid. For the angular set $S$ of either part about its circle center we have $|S-S|\le2u+1=a+1$. If $d=s_1-s_2\in S-S$, the sets $S-s_1,S-s_2\subseteq S-S$ overlap in at least $a-1$ elements, so $|S\cap(S+d)|\ge a-1$. For $d,e\in S-S$ the two subsets $S\cap(S+d)$ and $S\cap(S+e)$ therefore intersect, proving $d-e\in S-S$. Thus $S-S$ is a subgroup. Each part is either a regular $a$-gon or a regular $(a+1)$-gon with one vertex missing.

The latter case cannot occur. Every noncentral opposite pin sees the vertices in equal-distance pairs. Reflection about the radial line through the pin therefore preserves the part, since on a circle, two points equidistant from a noncentral pin are such a reflected pair. A regular polygon with one vertex removed has only one reflection axis through its center. Indeed a reflection carrying one vertex to another preserves the full regular polygon and must hence fix the missing vertex. All opposite pins, including a possible central pin, would lie on that axis, violating no three collinear.

Both parts are now regular $a$-gons. They have the same internal distance set, hence equal side lengths and equal circumradii $R$. In the even case they are concentric since the centroid and circumcenter of a regular polygon agree.

For odd $a\ge3$ no opposite pin can be at the center as its class would have size $a$. Each $x\in A$ sees $B$ in equal-distance pairs except for one singleton. Reflection in the radial line through $x$ preserves $B$, with the singleton the unique vertex on that axis. Let $s$ be the signed radial coordinate of $x$ about the center of $B$, taking the singleton's direction as positive. Then

$$
 a(s^2+R^2)+(s-R)^2=2\sum_{d\text{ crossing}}d^2.
$$

The right side sums once over the distinct crossing lengths and is independent of $x$. Thus $s$ has at most two possible values. If the centers differed, the circumcircle of $A$ would meet these two circles about the center of $B$ in at most four points, impossible for $a\ge5$. For $a=3$ put $w=s/R$. The crossing squared lengths divided by $R^2$ are $(w-1)^2$ and $w^2+w+1$. Their absolute difference $3|w|$ and their sum $2w^2-w+2$ determine $w$. Thus all three vertices have one radius about the center of $B$, again proving concentricity.

In all cases the radial line of any vertex of $A$ is a symmetry axis of $B$. The directions along the symmetry axes of a regular polygon are spaced by half a vertex step. Since the polygons are disjoint and have equal radii, their angular offset is a half-step. Their union is a regular $n$-gon with alternating parts. Even and odd chord steps give disjoint palettes. Conversely, both listed configurations with their indicated cuts meet the bound by direct counting.

## Consequences for a smallest counterexample

A smallest counterexample to the unpinned half bound has even size, since removing a point from an odd one would preserve the violation. By minimality it has $D(P)=n/2-1$ and every nontrivial cut satisfies the hypothesis on $A$. If $h$ counts lengths realized both internally and across the partition, the equality classification gives
$$
 h=u+v-D(P)\ge2.
$$

Hence even after dropping any one class of equal-length comparisons, the binary system $x_p+x_q=x_r+x_s$ for all remaining $|p-q|=|r-s|>0$ still has rank $n-1$. A nonconstant solution would otherwise define a cut with at most one mixed length.

Equation (2) gives the stronger quantitative constraint
$$
 h\ge u_0+\left\lceil\frac{ab}{b+2u_0}\right\rceil-\frac n2+1 .
$$

For every positive integer $j$ with $j(j+1)b\ge2a$, the integer inequality $\binom s2\ge js-j(j+1)/2$ also gives $I(B,A)\ge jab-j(j+1)bv/2$. Solving as in (2), with nonnegative coefficient of $u$, gives

$$
 h\ge u_0+\left\lceil\frac{2a(jb-u_0)}{j(j+1)b}\right\rceil-\frac n2+1 .
$$

Taking $j=3$ and $b$ nearest to $n/\sqrt{13}$ forces $h\ge (4-\sqrt{13})n/6-O(1)$. Indeed with $x=b/n$, the leading coefficient of $n$ is $(8-13x-1/x)/12$, maximized at $x=1/\sqrt{13}$.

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

## Cuts where no hypothesis on the larger part is needed

If $b\ge7$ and $b\ge n/15$, the lower bound and equality classification above hold without assuming $D(A)\ge\lfloor a/2\rfloor$. The balanced case already used no such assumption. For $b<a\le2b$ use $\binom s2\ge 2s-3$ in the target count. This gives $T(P,A)\ge a(2n-a-1)/3$ and hence
$$
 n(u+v)\ge T(P,A)+T(P,B)\ge a(2n-a-1)/3+ab.
$$
Subtracting $n^2/2$ leaves a lower bound $[(a-b)(3b-a)-2a]/6>0$. Indeed with $d=a-b$ the numerator is $d(2b-d)-2(b+d)$, concave and positive at both endpoints of $2\le d\le b$.

For $2b\le a\le14b$, the same integer inequality gives $I(A,A)\ge2a(a-1)-3au$. Combining the perpendicular bisector bound with $I(B,A)\ge ab(a/v-1)/2$ yields
$$
 6(u+v)\ge 2a-b-2+ab/v+6v\ge 2a-b-2+2\sqrt{6ab}>3n.
$$
For the last step, $2\sqrt{6x}-x-4$ on $2\le x=a/b\le14$ is concave and bounded below by $\sqrt{336}-18>2/7$. This proves the unconditional assertion for these cuts.
