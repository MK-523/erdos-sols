# Residue classes in a least counterexample

Let $P$ be a counterexample of smallest cardinality to the unpinned half bound for planar points with no three collinear. Then $n=|P|$ is even and $k=D(P)=n/2-1$, by deleting one point. We give restrictions on the pattern of distances in any reduction of $P$ to a quadratic norm in characteristic two. These restrictions do not require a fixed residue field size.

**Theorem.** Suppose a map from $P$ to a field $F$ of characteristic two labels the points, with at least two labels used. Let $u\mapsto\bar u$ be a field automorphism of order dividing two and put $N(u)=u\bar u$. Require that equal real lengths give equal values of $N(u-v)$ on their endpoint labels. Every such map has these properties.

- Every occupied label class has fewer than $n/2$ members.
- If there are at most four occupied labels, or if any one class contains at least $n/3$ points, there are three or four, all at one nonzero norm distance from one another.
- In this last case a translation and scaling of the labels places them in the four-element subfield, on which the involution is nontrivial.

In particular, suppose the points, after a similarity, have complex coordinates in a conjugation-stable field with a conjugation-invariant nonarchimedean valuation of residue characteristic two. Divide translated coordinates by a difference of minimum valuation, making every coordinate integral and ensuring the presence of residues zero and one. Reduction supplies the required map since $|z-w|^2=(z-w)\overline{(z-w)}$. If the involution's fixed residue field is $\mathbb F_{2^f}$ for even $f$, then at least five classes must be occupied and each has fewer than $n/3$ points. Indeed $3\mid 2^f-1$ puts both nontrivial cube roots in the fixed field.

## Counting tools

Write $I(X,Y)$ for the number of isosceles triangles counted with a pin in $X$ and an unordered pair of distinct targets in $Y$. Every target pair has at most two witnesses, so $I(P,Y)\le |Y|(|Y|-1)$. A nonempty class of $s$ targets around a pin contributes $\binom s2\ge s-1$. Consequently, if $a=|A|$ and the internal lengths of $A$ number at most $u$, then
$$
 I(P\setminus A,A)\le au.
$$
If each of $b$ outside pins sees at most $v$ lengths to $A$, Cauchy–Schwarz on the sizes of its distance classes gives
$$
 \frac{ab}{2}\left(\frac av-1\right)\le au,\qquad
 v\ge\frac{ab}{b+2u}. \tag{1}
$$

For a label class $A$ of size $a$, put $b=n-a$. Its internal lengths have residue norm zero and its crossing lengths have nonzero residue norm, so their numbers $u,v$ satisfy $u+v\le k$. If $a\ge b$, minimality gives $u\ge u_0=\lfloor a/2\rfloor$. For any $t\ge(a-1)/2$ we have $b+2t\ge n-1>\sqrt{2ab}$ for $n\ge4$, so $t+ab/(b+2t)$ is increasing on that interval. Hence (1) yields
$$
 k\ge u_0+\frac{ab}{b+2u_0}
 \ge \frac{a-1}2+\frac{ab}{n-1}>\frac{n-1}2.
$$
In the last step $2a>n-1$ was used. This is impossible. Thus $a<n/2$ for every class.

**Deletion observation.** For any nonempty $X\subset P$ of size $s\le n/2$, let $Y$ consist of those points of $P\setminus X$ whose distances to $X$ are all absent from $P\setminus X$. Then $|Y|<n/2$. Indeed the number $v$ of lost lengths is at most $\lceil s/2\rceil-1<s/2$ by minimality. If $Y$ is nonempty then $v>0$, so (1) with target $Y$ and $s$ pins in $X$, taking $u=k-v$, gives
$$
 |Y|\le v(1+2(k-v)/s)<k.
$$
The right side is increasing up to $s/2$ since $s\le2k$, and at $s/2$ it equals $k$. In particular, no class can account for all occurrences of all its incident nonzero colors. Here a color is a norm value on a pair of distinct occupied labels.

**Many palettes.** Fix a target class $A$ of size $a$. Partition the outside pins into groups of sizes $s_j$ so the palettes of their distances to $A$ are disjoint between groups. Write $v_j$ for their sizes. The palettes are also disjoint from the $u$ internal lengths of $A$. We have
$$
 k\ge \sum_j F_a(s_j),\qquad
 F_a(s)=\min\{2s,(a+s)/2,a\}. \tag{2}
$$
In fact, the inequalities $\binom l2\ge l-1$ and $\binom l2\ge2l-3$ for $l\ge1$ show that a group of size $s$ with palette size $v$ contributes at least $as-sv$ and at least $2as-3sv$ to the outside witness count. If $s\le a/3$, the latter gives $2as-av$. If $a/3\le s\le a$, take the convex combination with weight $(a/s-1)/2$ on the latter to obtain $a(a+s)/2-av$. If $s\ge a$, scale the former bound by $a/s$ using nonnegativity of the count. In every case the contribution is at least $a F_a(s)-av$. Summing and applying the bound $au$ proves (2).

In particular, with $g_a(s)=2F_a(s)-s=\min\{3s,a,2a-s\}$, each such partition must satisfy
$$
 \sum_j g_a(s_j)\le 2k-(n-a)=a-2<a. \tag{3}
$$

## Three or four occupied labels

Two classes are impossible by the size bound. With three classes a nonmonochromatic triangle has a vertex all of whose incident edge colors are absent on the opposite edge. Deleting that class contradicts the deletion observation.

We record two facts about a monochromatic triangle in the norm geometry. Normalize two of its vertices to $0,1$, so that all its norm values are one. Its third vertex $w$ satisfies $w\bar w=1$ and $w+\bar w=1$, so $w^2+w+1=0$ and $\bar w=w^2$. Thus any fourth vertex joined to two vertices of the triangle by the same color is forced to be the other root after the corresponding normalization. All six edges then have that color. Also, if a fourth vertex is joined in that color to only one vertex of the triangle, its other two incident colors are distinct. Indeed we may place the shared vertex at zero and the others at $w,\bar w$ by scaling. If $N(z)=1$ and $N(z-w)=N(z-\bar w)$, then $z+\bar z=0$, forcing $z^2=1$ and $z=1$, the fourth vertex completing the monochromatic set.

Now suppose four classes occur. Write $A$ for a largest class of size $a$. Its three incident colors cannot all differ, as (2) would give $k\ge n-a$ by $F_a(s)\ge s$ for $s\le a$.

### Exactly two colors from the largest class

Suppose the colors to $B,C$ are the same and the color to $D$ is different. Denote the other class sizes by $b\ge c$ and $d$, respectively. By (3),
$$
 g_a(b+c)+g_a(d)<a.
$$
Since $b+c+d>a$, we must have $b+c>a$. Otherwise both arguments are at most $a$, on which range $g_a(s)\ge s$. This forces $d<a/3$ and
$$
 b+c>a+3d. \tag{4}
$$

The color on $BC$ must agree with $BA$. Otherwise at target $B$ combine $D$ with $A$ or $C$ into two disjoint palettes according to the color on $BD$. For the grouping $a+d,c$, the sum in (3) is
$$
 2b-a-d+\min(3c,b)\ge b
$$
by (4). For the grouping $a,c+d$ it is $2b-a+\min(3(c+d),b,2b-c-d)$. This too is at least $b$, since $a-b<c-3d$ and $c\le b$. Both contradict (3).

The triangle $ABC$ therefore has a common color. Since $AD$ is different, $D$ touches at most one of these vertices in that color by the norm facts. Deleting $D$ loses every length on its edges to at least two of $A,B,C$, representing at least $b+c>n/2$ points by (4). This contradicts the deletion observation.

### Exactly one color from the largest class

If $A$ has a common incident color, then some edge among the other three classes must have this color, by the deletion observation applied to $A$. Call this edge $BC$ with $b\ge c$. Unless all edges agree, the colors $BD,CD$ are distinct from each other and from the common color, by the norm facts. Here $D$ denotes the fourth class, of size $d$.

Let $u$ be the number of lengths used anywhere inside a class, $R$ the number in the common color and $V$ the sum of the counts on $BD,CD$. These palettes are disjoint and exhaust the lengths. Applying (2) at $D$ with three separate groups gives $d<b$, for otherwise $k\ge d+b+c=n-a$. Put $x=b+c$ and $y=x+d=n-a>a$. All $V$ lengths disappear on deleting $D$, so $V<d/2$. Applying (1) separately with targets $B,C$ and pins $D$ gives
$$
 \frac{xd}{d+2u}\le V<d/2.
$$
For target $A$, outside pins see at most $R$ labels, hence $y(a-R)\le au$. From $u+R+V=k<n/2$ we conclude
$$
 0<V<\frac{(y-a)(y-2u)}{2y}.
$$
In particular $2u<y$. The first inequality on $V$ gives $2x<d+2u<d+y$, or $x<2d$. Since $x>d$ we have $y/3<d<y/2$, hence $dx>2y^2/9$. Combining the bounds,
$$
 \frac{4y^3}{9}<2ydx<(y-a)(y-2u)(d+2u)
 \le \frac{(y-a)(y+d)^2}{4}\le\frac{3y^3}{8},
$$
where $y\le3a$ and $d<y/2$. This contradiction concludes the proof for at most four labels.

## A large class forces a single nonzero color

Suppose $A$ is a largest class of size $a\ge n/3$. Write
$$
 y=n-a=a+g,\qquad 0<g\le a.
$$
Group the other classes by their color to $A$. Some group must have size strictly larger than $a$, since otherwise (2) would give $k\ge y$. Denote its color by $\lambda$, its size by $s$, and the remaining number of points by $d=y-s$. Let $u$ count all lengths of color zero, $R$ those of color $\lambda$, and $V=k-u-R$ all remaining lengths. We show $V=0$. Suppose to the contrary that $V>0$.

### Two bounds from the large class

We have $u\ge(a-1)/2$ by minimality. The $s$ pins use at most $R$ lengths to $A$ and the $d$ pins use at most $V$. The integer witness bounds and the budget $au$ give
$$
 s(a-R)+d(2a-3V)\le au.
$$
Substituting $R=k-u-V$ gives
$$
 (y-4d)V\le sg/2-s-(s-a)u-2ad
 < \big(g^2-d(g+3a)\big)/2.
$$
Here $d<g$, so we first justify that $y-4d$ is positive. Apply (3) to groups $s,d$. Since $s-a\le a$, we have $g_a(d)<s-a\le a$, forcing $3d<s-a$ and $4d<g$. In particular, using $y(g+3a)\ge4g^2$, we obtain
$$
 V<g^2/(2y)\le g/4. \tag{5}
$$
Applying Cauchy–Schwarz to the $d$ pins instead gives
$$
 \frac{da(a-V)}{2V}\le au-s(a-R)
 \le \frac{g^2}2-sV.
$$
Indeed $au-s(a-R)=(a-s)u+s(g/2-1-V)$, and the desired bound follows by $u\ge(a-1)/2$. Thus
$$
 da(a-V)\le V(g^2-2sV)\le \frac{g^4}{8s}.
$$
Using $V<g/4$ from (5) and $s>a+3g/4$ gives
$$
 \frac dg\le\frac{g^3}{6sa^2}<\frac{g}{6(a+3g/4)}\le\frac{2}{21}<\frac1{10}.
$$

### A group of size at least $a$

Translate $A$'s label to zero and scale one $\lambda$-neighbor to one. The $s$ points have labels of norm one. For two such labels $z,w$, the edge between them has normalized norm one precisely when $z/w$ is a primitive cube root with inverse its conjugate. These roots, together with one, form a group of order one or three, according to whether the roots exist with this property. Thus the $s$ points split into groups occupying at most three labels each. Edges between different labels of the same group have color $\lambda$. All edges across groups use the palette of size $V$.

We claim that one group has size $b\ge a$. Otherwise we can find a union of groups of size
$$
 s/2\le q\le\max(a,2s/3).
$$
Indeed a single group of size at least $s/2$ suffices. If there is none, a group of size at least $s/3$ has a suitable complement. If all sizes are less than $s/3$, add groups until reaching $s/3$ and take the larger of this union and its complement among the $s$ points.

With this union of size $q$ as the target set, witness contributions from $A$ are at least $a(q-R)$, and we can apply Cauchy–Schwarz to the $s-q$ pins in the other groups, giving
$$
 (s-q)(q-V)\le 2V(k-a+aR/q).
$$
Put $h=g/a$, $w=V/a$, $S=s/a$, $z=q/a$. Since $R\le y/2-V$, we get
$$
 (S-z)(z-w)\le w\left(h+\frac{1+h-2w}{z}\right).
$$
We have $0<h\le1$, $S>1+9h/10$ and $w<h/4$. Increasing $w$ to $h/4$ decreases the left side and increases the right side. The difference of the two sides is concave in $z$, so it suffices to contradict the inequality at $S/2,2S/3,1$.

- At $z=S/2$, the left side divided by $h$ is at least $(1+0.9h)(1+0.4h)/(4h)\ge133/200$, while the right side divided by $h$ is at most $(h+(2+h)/(1+0.9h))/4\le49/76$. These functions are respectively decreasing and increasing for $0<h\le1$.
- At $z=2S/3$, the left side divided by $h$ is at least $(1+0.9h)(2+1.05h)/(9h)\ge1159/1800$, again minimized at $h=1$. The right side divided by $h$ is at most $(1+3\cdot2/4)/4=5/8$.
- At $z=1$ the two sides divided by $h$ are respectively at least $0.9(1-h/4)\ge27/40$ and at most $(1+3h/2)/4\le5/8$.

This proves the claim.

### Deleting every other group

Let $B$ be this group, and set $E=P\setminus(A\cup B)$, of size $e$. Since $e\le n-2a\le n/2$ and all $V$ lengths disappear upon deleting $E$, we have $0<V<e/2$ by minimality. The $d$ pins outside the norm circle and $A$ see $A$ only in these $V$ lengths. The other $e-d$ pins of $E$ see $B$ only in these lengths. For targets $A$, pins in $B$ use at most $R$ lengths. For targets $B$, pins in $A$ use at most $R$ lengths and internal lengths of $B$ number at most $k-V$. Subtracting the contributions of pins in $B$ or $A$ from the respective witness budgets gives
$$
 \frac{da(a-V)}{2V}\le au-b(a-R),\qquad
 \frac{(e-d)b(b-V)}{2V}\le b(k-V)-a(b-R).
$$
Put $x=b/a\ge1$. Since $R\le y/2-V$ and $k<n/2$, we have
$$
 \begin{aligned}
 \frac{1+h-x}{2w}=\frac{e}{2V}
 &\le \frac{au-b(a-R)}{a(a-V)}+
 \frac{b(k-V)-a(b-R)}{b(b-V)}\\
 &< \frac{(1-x(1-h))/2-xw}{1-w}
 +\frac{(xh+1+h)/2-(x+1)w}{x(x-w)}
 =:F(x,h,w).
 \end{aligned}
$$
For the first fraction we used $au-b(a-R)=a(k-V)-ab+(b-a)R$.

It remains to prove $G=1+h-x-2wF(x,h,w)\ge0$. Since $V<e/2$, we have $x-1+2w<h\le1$, and $G$ is affine in $h$. At the lower endpoint $h=x-1+2w$, we have
$$
 F=\frac{(x-1)^2}{2(1-w)}+\frac{x}{2(x-w)}
 \le\frac{(x-1)^2}{x}+\frac{x}{3x-2}\le1.
$$
Indeed $w\le1-x/2$, and the last sum is convex in $x\in[1,2]$ and equals one at both endpoints. Thus $G\ge0$ there.

At $h=1$ the function $G$ is concave in $x$, since the first fraction of $F$ is affine in $x$ and the second equals
$$
 \frac{1/2-w}{x-w}+\frac{1-w}{x(x-w)},
$$
which is convex for $x\ge1$ and $0<w\le1/4$. The interval $1\le x\le2-2w$ has its upper endpoint already covered by the preceding case. At $x=1$ we get $G=(1-2w)(1-3w)/(1-w)\ge0$. This proves the inequality and gives the desired contradiction. Therefore $V=0$. All distinct labels have one common norm distance, and the triangle calculation above bounds their number by four.

## A restriction on the next scale

Suppose the labels come from a conjugation-invariant valuation as above and there are exactly three occupied labels, with classes $A,B,C$. If $|A|,|B|\ge n/3$, then
$$
 \operatorname{diam}_v C\le \max\{\operatorname{diam}_v A,\operatorname{diam}_v B\}.
$$
Here the comparison uses the valuation metric. Equivalently, if $C$ contains a pair of difference valuation $\delta$, then $A$ or $B$ contains such a pair with valuation at most $\delta$. In particular, with three equally sized classes, the first refinement of the labels must split at least two of them.

Normalize as before so that cross differences have valuation zero. Suppose for a contradiction that $x,y\in C$ satisfy $v(x-y)=\delta$ and all differences inside $A$ and inside $B$ have valuation greater than $\delta$. Classify the squared lengths across distinct labels by their residues modulo the ideal of elements of valuation greater than $\delta$. This is well defined since they are integral. All $AB$ lengths have one residue $r$. For a fixed pin in $C$, its lengths to $A$ have one residue, possibly different from $r$, and likewise for $B$.

Write $R$ for the number of crossing lengths having residue $r$, $V$ for the number of other crossing lengths, and $u=k-R-V$ for the number of lengths internal to one or more classes. Let $d_A$ count pins in $C$ with residue different from $r$ to $A$, and define $d_B$ analogously. If $V>0$, then
$$
 d_A<V,\qquad d_B<V.
$$
To prove the first bound set $a=|A|$, $g=n-2a$, $d=d_A$, $s=n-a-d$. Since $d\le |C|\le a$ and $n-a>a$, (2) applied to the $s,d$ groups forces $s>a$. The witness bounds from the large-class argument, applied to the $d$ exceptional pins $C'$, give
$$
 \max\left(0,\frac{da(a-V)}{2V}\right)\le I(C',A)\le au-s(a-R)\le g^2/2-sV.
$$
Since $g\le a$ and $s>a$, first $V<a/2$ and then $d<V$, using $g^2/2-sV<a(a-V)/2$. The same argument applies to $B$.

All $V$ lengths would disappear upon deleting the union of the two exceptional sets from $C$, of cardinality less than $2V$. This contradicts minimality. Hence every crossing length has residue $r$.

Take any representatives $p\in A$, $q\in B$. Since
$$
 (x-p)\overline{(x-p)}-(y-p)\overline{(y-p)}
 =(x-y)\overline{(x-p)}+\overline{(x-y)}(y-p)
$$
has valuation greater than $\delta$, division by $x-y$ and reduction to the residue field give $\overline{[x-p]}+\xi[x-p]=0$, for $\xi=[\overline{(x-y)}/(x-y)]$. The same holds with $q$ replacing $p$. Thus $[x-p]/[x-q]$ is fixed by the involution. This is impossible because the three labels are equilateral, so this ratio is a primitive cube root whose conjugate is its inverse.

## Simultaneous splitting for three equally sized classes over $\mathbb F_4$

Suppose the entire residue field is $\mathbb F_4$ and the three occupied classes $A,B,C$ have the same size $m=n/3$. Then
$$
 \operatorname{diam}_v A=\operatorname{diam}_v B=\operatorname{diam}_v C.
$$

To prove this, let $\delta>0$ be the smallest valuation of a difference internal to a class. Split each class into children according to congruence modulo the ideal of valuation greater than $\delta$. Suppose for a contradiction that $C$ has only one child. All differences among the children of the same class have valuation $\delta$.

### Two possible reduced values

All crossing squared lengths already agree modulo the maximal ideal. For each pair of different classes the squared lengths on that pair agree modulo the ideal of valuation at least $\delta$, by expanding the norm. The three resulting values in this latter quotient must coincide. Otherwise one class would have both its incident values absent from the opposite edge, contradicting the deletion observation. This uses the fact that internal lengths have positive squared-length valuation and are separate from the crossing lengths.

Modulo the ideal of valuation strictly greater than $\delta$, crossing squared lengths now take at most two values. Indeed any two nonzero differences of such squared lengths of valuation exactly $\delta$ have ratio of residue one, since conjugation fixes the ratio and the fixed residue field is $\mathbb F_2$. Moreover, this refinement of any fixed pair of classes is additive in the two endpoints. To see this, choose representatives $p,q$ in those classes, and let $p',q'$ vary in them. Writing $t=p'-p$, $u=q'-q$, the change in squared length modulo the ideal of valuation greater than $\delta$ is
$$
 (t-u)\overline{(p-q)}+\overline{(t-u)}(p-q).
$$
Each summand coming from one endpoint has the same two possibilities, zero and the unique nonzero change, since the other endpoint can be kept fixed. A point's two contributions towards the other two classes determine its child. Indeed if points in distinct children made the same contributions to both, the calculation at the end of the preceding section with $x,y$ those points and $p,q$ representatives in the other classes would again yield a fixed primitive cube root. In particular, as at least one class splits, both crossing values must occur.

### Counting the refined colors

In this proof divide all point counts and length counts by $m$ and witness counts by $m^2$. Each class now has size one. Call the more frequent value to $C$ red, counting the points in $A\cup B$ joined in that value to $C$, and the other value blue. Each point sees $C$ in a single value. Let $d_A,d_B$ be the sizes of the sets seeing $C$ in blue, and $d=d_A+d_B\le1$. By (2) applied to target $C$ we have $d<1$, since $d=1$ would require $k/m\ge2$.

Let $R,V$ count the distinct red and blue lengths. Let $W$ count the lengths between children of the same class and $U$ those within children. These are disjoint palettes, since the latter two kinds have squared-length valuations $2\delta$ and greater than $2\delta$ respectively. Write $T=V+W$. We have $V,W>0$ and
$$
 R+T+U=3/2-1/m,\qquad U\ge(1-1/m)/2,
$$
using minimality for $C$. The outside witness budget for target $C$ gives
$$
 (2-d)(1-R)+d\frac{1-V}{2V}\le U.
$$
Consequently
$$
 U+2T+\tau\le1-\frac{2-d}{(1-d)m},
 \qquad \tau=\frac{d}{1-d}\left(\frac1{2V}-1+T\right).
 \tag{6}
$$
Since $1/(2V)-1+T\ge1/(2T)-1+T>0$, it follows that $2T+\tau<1/2$. Thus $T<1/4$ and $\tau\ge5d/4$.

By additivity, the edges of $AB$ are blue exactly when the two endpoints have different binary labels. Indeed the additive group of the changes has order two, and the initial value for the representatives can be absorbed into one of the two labels. Let $x,y$ be the sizes of the sets of label one in $A,B$, respectively. The normalized number of blue edges between $A,B$ is
$$
 Q=x+y-2xy.
$$
For target $A$, pins from $C$ contribute at least $1-d_A-R$ witnesses. Pins from $B$ contribute at least $2Q-3V$ just from blue edges, by the integer witness bound before scaling. Their sum is at most $U+W$. Exchanging $A$ and $B$ gives
$$
 Q<1/4+V+\min(d_A,d_B)/2
 <1/2-3d/8,
$$
using $2T+\tau<1/2$ and $\tau\ge5d/4$. Since $(1-2x)(1-2y)=1-2Q>0$, we can interchange both binary labels so $x,y<1/2$.

Write $e=x+y<1$. We have $Q\ge e-e^2/2$, so $d<(4/3)(1-e)^2$. In particular $e+d\le1$. This follows immediately if $e\ge1/4$, and otherwise follows from $d<2/5$ by (6).

### Deletion and the final witness bound

Delete from $A$ and $B$ all points of label one and all points seeing $C$ in blue. In $A$ the deleted size is $s_A=x+t_A$, where $t_A$ counts the deleted points of label zero. Similarly $s_B=y+t_B$, and $t_A+t_B\le d$. Put $l=s_A+s_B\le e+d\le1$. The remaining points of each class belong to one child, since the two contributions determine the child. All surviving crossing edges are red. Thus deletion loses at least $T$ lengths in the normalized units, giving $0<2T<l$ by minimality.

Exchange $A,B$ if necessary to have $s_A\le s_B$. The remaining part of $A$ has size $1-s_A$ and internal palette of size at most $U$. Its distances to the deleted part of $A$ use only the $W$ lengths, since these points were in different children. Its distances to the points of label one in $B$ use only the $V$ blue lengths. Applying the outside witness bound to this target yields
$$
 U\ge(1-s_A)\left(\frac{s_A}{2W}+\frac{y}{2V}\right)-\frac{s_A+y}2.
$$
Since $\tau\ge t_B((1-s_A)/(2V)-1)$, adding and applying Cauchy–Schwarz gives
$$
 U+\tau\ge \frac{(1-s_A)(\sqrt{s_A}+\sqrt{s_B})^2}{2T}-\frac{l+t_B}{2}
 \ge \frac l{2T}-\frac{l+t_B}{2}.
$$
For the second inequality, the numerator divided by $l$ is at least $(1-s_A)(1+2s_A)$, using $s_A\le s_B$ and $l\le1$. This is at least one since $s_A\le1/2$.

Finally $0<2T<l\le1$ gives $2T+l/(2T)\ge1+l$. Hence $U+2T+\tau\ge1+(l-t_B)/2\ge1$, contradicting (6). This proves simultaneous splitting.

## A cyclic pattern of binary splits is impossible

Keep the assumptions of the preceding section, so all three classes split at the first refinement. Suppose that for every individual pin in $B$ its lengths to $A$ have just one of the two refined values, and cyclically the same holds from $C$ to $B$ and from $A$ to $C$. This is impossible.

Use the previous normalization and notation for the palettes, now calling the more numerous palette by length count red, so $R\ge V$. The first-order description of the two crossing values applies unchanged. Let $u=U+W$. By minimality on $A$,
$$
 R+V=3/2-1/m-u<1.
$$
Let $p$ be the size of the set of pins in $B$ seeing $A$ in blue. Since the outside witness budget for $A$ is at most $u$ and the pins in $C$ contribute at least $1-R-V$, we have
$$
 \frac12\left(\frac{1-p}{R}+\frac pV-1\right)\le I(B,A)\le u-1+R+V<1/2,
$$
where $I$ is normalized by $m^2$. This forces $R>1/2$ and $p<V$. Indeed the expression in parentheses increases with $p$ and already exceeds one at $p=V$ by $1-V>R$.

By cyclic symmetry, the set of blue pins in each of $A,B,C$ has size less than $V$. Each such set consists of one child and its complement of another. The outgoing color is constant on the child, and the contribution to the other class is constant on the entire branch by hypothesis. Thus each of the two colors specifies at most one child, and each class splits. Deleting the three blue sets removes all $W+V$ lengths, so their largest size $s$ satisfies
$$
 2(W+V)<3s,\qquad s<V<1/2.
$$
In particular $W<s/2$. The complementary child of size $1-s$ has internal palette at most $U$, and pins from the blue child see it in at most $W$ lengths. Cauchy–Schwarz gives
$$
 u\ge W+\frac{s(1-s)}{2W}-\frac s2>1-s.
$$
The last inequality follows by setting $W=s/2$ in the decreasing function on $0<W\le s/2$. Yet $R>1/2$ gives $u<1-V<1-s$, a contradiction.
