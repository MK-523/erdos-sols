# Pinned distances and ramification above 2

This note extends the two-class argument of [Wu and Peng, *Average pinned distances in the rational plane*](https://hexagonmath.org/pdf/2612.00264v1). We retain their combinatorial induction, replace Gaussian integer parity by reduction at a ramified prime, and classify equality under this broader hypothesis.

## Statement

For a finite planar set $P$, let $D_P(p)$ count the distinct positive distances from $p$ to $P$. Suppose $P$ has $n\ge2$ points and no three collinear.

Assume that, after a similarity, the points are complex numbers in a field $E\subseteq\mathbb C$ stable under complex conjugation. Suppose $E$ has a nonarchimedean valuation preserved by conjugation, whose residue field has characteristic 2 and on which conjugation acts trivially. Then
$$
 \sum_{p\in P}D_P(p)\ge n^2/2.
 \tag{1}
$$
In particular some point determines at least $\lceil n/2\rceil$ distances.

Within these hypotheses, equality occurs precisely in the following cases.

- There are two points.
- There are four vertices of a rhombus.
- $n\ge8$ is a power of two, and the points form two concentric regular $(n/2)$-gons with angular offset $2\pi/n$ modulo $4\pi/n$. The radii may differ.

The original hypotheses, including absence of collinear triples, still apply to each listed configuration.

## Arithmetic criteria

**Coordinate fields.** Suppose a similarity puts $P$ in $F^2$ for a real number field $F$ with a prime above 2 of odd ramification index $e$. Take $E=F(i)$. At any prime of $E$ above the chosen prime, $(1+i)^2=2i$ shows that the normalized integer valuation of 2 must be even. This valuation is $e$ times the relative ramification index, which is at most 2. Therefore the prime ramifies in $E/F$. A ramified prime in a quadratic extension has a unique prime above it and residue degree one, so conjugation preserves the valuation and acts trivially on the residue field. This covers every real number field of odd degree, since the sum over primes above 2 of the products of ramification indices and residue degrees equals the field degree. It also covers even-degree fields unramified at some prime above 2.

**Squared distances alone.** For $n\ge3$ normalize by a similarity so two points are $0,1\in\mathbb C$. Suppose the normalized squared distances generate a number field $K\subseteq\mathbb R$. Choose a third point $w$, put $u=\operatorname{Re}w$ and $\Delta=|w|^2-u^2>0$. By polarization $u\in K$, so $\Delta\in K$. This is the Gram determinant of $1,w$ as planar vectors. For any point $z$, both $\operatorname{Re}z$ and $\operatorname{Re}(z\overline w)$ lie in $K$, whence
$$
 \frac{\operatorname{Im}z}{\operatorname{Im}w}
 =\frac{\operatorname{Re}(z\overline w)-u\operatorname{Re}z}{\Delta}\in K .
$$
All points therefore lie in $E=K(\sqrt{-\Delta})$. The hypothesis holds if some prime above 2 ramifies in $E/K$. This applies in particular if the normalized valuation of $\Delta$ at that prime is odd, since $-\Delta$ becomes a square upstairs.

These are sufficient conditions. At an unramified prime with relative residue degree two, conjugation on the residue field is nontrivial.

## The partition and the count

Every subset $S\subseteq P$ of at least two points admits a partition into two nonempty parts such that each pin in $S$ sees disjoint positive distance sets to the two parts. Choose $z_0,z_1$ whose difference has minimum valuation among the differences of distinct points in $S$. Replace each point $z$ by $(z-z_0)/(z_1-z_0)$. This similarity makes the transformed points integral for the valuation, with at least two distinct residues, 0 and 1. If $[x]$ denotes the residue of $x$, then
$$
 [|x-y|^2]=[(x-y)\overline{(x-y)}]=([x]-[y])^2.
$$
For fixed $x$ this determines $[y]$ uniquely because squaring is injective in a field of characteristic two. Take any nonempty proper subset of the occupied residues as one part and the rest as the other part.

The remainder uses only this hereditary partition property. Define $T(X,Y)$ to be the sum over pins in $X$ of their numbers of distinct positive distances to $Y$. Write $I(X,Y)$ for the number of unordered pairs of distinct targets in $Y$ equidistant from a distinguished pin in $X$, summed over the pins. A distance class of size $j$ contributes $\binom j2\ge j-1$. The perpendicular bisector of each base contains at most two points of $P$. Consequently
$$
 T(X,Y)\ge |X||Y|-|X\cap Y|-I(X,Y),\qquad I(P,Y)\le |Y|(|Y|-1).
 \tag{2}
$$

Induct on $n$, starting with $n=2$. For $n>2$ take a partition $P=A\sqcup B$ as above, with $a=|A|\ge b=|B|$. By (2), $T(P,B)\ge ab$. Put $U=T(A,A)$ and $V=T(B,A)$. Since $a\ge2$, induction gives $U\ge a^2/2$. Also
$$
 I(B,A)\le a(a-1)-I(A,A)\le U.
$$
The $V$ nonempty classes from pins in $B$ to targets in $A$ have sizes summing to $ab$ and squared sizes summing to $ab+2I(B,A)\le ab+2U$. Thus
$$
 T(P,A)=U+V\ge U+\frac{(ab)^2}{ab+2U}
 \ge \frac{a^2}{2}+\frac{ab^2}{a+b}
 \ge \frac{a^2+b^2}{2}.
$$
The middle inequality uses that $u+(ab)^2/(ab+2u)$ has derivative at least $1/2$ for $u\ge a^2/2$. Adding $T(P,B)$ proves (1) by disjointness at each pin.

## Equality

For $n>2$ equality requires $a=b$ and $T(A,A)=a^2/2$. By symmetry both halves attain equality. Equality in Cauchy–Schwarz forces all cross-distance classes from any pin into the opposite half to have size exactly two. Equality in $I(B,A)\le a(a-1)-I(A,A)\le U$ also forces every pair in $A$ to have exactly two bisector witnesses in $P$, and likewise for $B$. These statements apply recursively at each equal split, so $n$ must be a power of two. These are the equality conditions of Wu and Peng's combinatorial argument.

We prove the stronger assertion that in every such split, the two halves are the two concentric polygons in the classification. When $n=4$, the two members of each half lie on the perpendicular bisector of the other half. The diagonals therefore bisect one another at right angles, giving a rhombus. Here a regular two-gon means an antipodal pair.

Now assume $n\ge8$ and the stronger equality description at smaller sizes. Split $A$ into two parts $C,D$ by the same partition property. By induction they are two concentric regular $n/4$-gons with the half-step offset. Every base inside $C$ or inside $D$ already has two witnesses in $A$ by equality for $A$. Therefore any $p\in B$ sees distinct distances to the members of $C$, and likewise to the members of $D$. Because every class from $p$ to $A$ has size two, the two lists of distances agree. For $s$ vertices of a regular polygon about $O$ of radius $r$, including an antipodal pair when $s=2$, the sum of squared distances to $p$ is $s(|p-O|^2+r^2)$. Hence $C,D$ have equal radii and $A$ is a regular $n/2$-gon. The same holds for $B$.

It remains to locate the two centers. Write $n/2=2h$, $h\ge2$, and place $A$ at the $2h$-th roots of unity. Every point $p\in B$ sees the vertices of $A$ in equal-distance pairs. It cannot be the center, which would give one class of size $2h$. Since a bisector of a chord of $A$ passes through the origin, the line through $0,p$ is a reflection axis of $A$. An axis through vertices would leave singleton classes at its two ends. Thus the axis passes through midpoints of opposite edges, so $\operatorname{Re}(p^h)=0$.

As $B$ is regular, write its points as $p=c+v\zeta$ with $v\ne0$ and $\zeta^{2h}=1$. The Laurent polynomial
$$
 (c+v\zeta)^h+(\overline c+\overline v\zeta^{-1})^h
$$
vanishes at all $2h$-th roots of unity. Reducing exponents modulo $2h$ gives a polynomial of degree less than $2h$ with $2h$ distinct roots. Its coefficient of $\zeta^{h-1}$ is $hcv^{h-1}$, because $1\le h-1<h$ and none of the negative powers contribute there. Hence $c=0$. The axes just determined give the required angular offset, and $A,B$ are the actual concentric polygons for the chosen split. This closes the strengthened induction.

Conversely, a pin on either polygon sees at most $n/4$ positive distances on its own polygon and at most $n/4$ on the other by reflection about the line from the common center to the pin. The rhombus and two-point cases are immediate. Under the stated hypotheses (1) forces equality.

