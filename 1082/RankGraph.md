# Two distances under a common angular group

**Proposed theorem.** Let $H\subset\mathbb R_{>0}$ and $\Gamma\subset S^1$ be finitely generated multiplicative groups of ranks at most $r$. Their torsion is unrestricted. Let $P$ be a set of $n$ distinct planar sites with $D(P)<\lfloor n/2\rfloor$. For any center $O$ and any $h>0$, restrict attention to circles of positive squared radius in $hH$. On each such circle partition sites by the ratio of directions lying in $\Gamma$. Write $m_a$ for the size of the largest class on the circle with squared radius $a$ and $B$ for the total number of occupied classes on all these circles. Then
$$
 B\sum_{a:m_a\ge 12} m_a^2 \ll_r n^{3/2}.
$$
In particular
$$
 \sum_{a:m_a\ge12}m_a \ll_r n^{3/4}.
$$
Consequently a single radial coset $hH$ cannot support a positive proportion of the population in angular classes of size at least 12 if there are only $o(n^{1/4})$ such classes per radius. Neither the spatial transfer nor the line hypothesis is needed.

We normalize $h=1$ by similarity. The arithmetic input is the [Evertse–Schlickewei–Schmidt theorem](https://arxiv.org/abs/math/0409604) as in [RotationRank.md](RotationRank.md), §4. We also use the two elementary consequences of that theorem proved there. Those consequences are independent of the proposed spatial transfer.

## An observation on radial parameters

For any Laurent polynomial of bounded complexity in a fixed number of variables from $H$ and $\Gamma$, partition its solutions into boundedly many families with fixed ratios of the monomials within each minimal vanishing block. The bound depends only on $r$ and the complexity. The coefficients may be arbitrary complex numbers. Indeed partition the summands into minimal vanishing groups, divide each by one term and apply the unit equation theorem in the image of the product group. Zero coefficients are removed. In particular, if two solutions in one such family have different tuples of radial variables $a_1,\ldots,a_j$ and $a_1',\ldots,a_j'$, then
$$
 a_i(t)=a_i(a_i'/a_i)^t
$$
gives a nonconstant one-parameter family of solutions for all real $t$, keeping every angular variable of the first solution fixed. The interpolated radial values need only be positive reals. They need not remain in $H$. The radial monomial ratios agree separately because taking absolute values eliminates the unit factors. Hence each block still vanishes. We will use the contrapositive to bound the number of radial tuples in a solution set.

For squared radii $a,b>0$, two squared distances $x,z>0$ realized at relative phases differing by a multiplier $\gamma$ satisfy
$$
 (z-A)^2=V,\quad A=x+L(a+b-x),\quad
 V=L(2-L)(4ab-(a+b-x)^2),\quad
 L=1-\operatorname{Re}\gamma. \tag{1}
$$
This follows by eliminating the original phase in the cosine law. Only use shifts with $0<L<2$ and $L\ne1/2$. These exclude $1,-1,e^{\pm i\pi/3}$. In Laurent polynomials take $\operatorname{Re}\gamma=(\gamma+\gamma^{-1})/2$.

**First bound.** Given $x,z>0$, only $O_r(1)$ pairs $a,b\in H$ can occur in (1) with $\gamma\in\Gamma$. If the one-parameter family existed, $V$ would be nonnegative for every $t$. Yet $4ab-(a+b-x)^2$ is negative whenever $|\sqrt a-\sqrt b|>\sqrt x$ or $\sqrt a+\sqrt b<\sqrt x$. With at least one nonconstant radial exponential, the difference of the square roots is unbounded in absolute value in some direction unless the two functions are identical. In that case both tend to zero in the other direction. This proves the bound.

## Two sources with a common neighbor

Identify angular shifts with their inverses. Color the finitely many shifts under consideration with three colors, so a shift and its negative square, when both present, receive different colors. The directed graph taking a shift to its negative square on inversion classes has outdegree at most one and has no loops after our exclusions. Every induced graph has average undirected degree at most two. Removing a vertex of degree at most two recursively gives the coloring.

**Second bound.** Fix $x\ne y$ positive. Suppose $z>0$ is joined to $x$ by (1) with $a,b,L$ and to $y$ with $c,d,M$, where all four squared radii are in $H$ and both angular shifts are in $\Gamma$ and have the same color. Then there are $O_r(1)$ possible radial quadruples $(a,b,c,d)$, independent of $x,y$ and the finite set of shifts.

Use $A,V$ from (1) and $A',V'$ from the other equation. Eliminating $z$ gives
$$
 ((A-A')^2-V-V')^2=4VV'. \tag{2}
$$
Suppose there is a nonconstant family of radial exponentials with fixed angles from the observation applied to (2). If $A-A'$ is not identically zero, (2) gives
$$
 4(A-A')^2 V=((A-A')^2+V-V')^2
$$
and the analogous identity for $V'$. Both $V$ and $V'$ are nonnegative on the dense set where the real analytic function $A-A'$ is nonzero, hence everywhere by continuity. This contradicts the argument of the first bound on a varying side. Thus $A=A'$ and $V=V'$ identically, and each side must have a varying radius by positivity and independence of distinct exponentials.

We compare coefficients. Write $T=e^{\lambda t}$ for any occurring nonzero exponent when there is just one. Distinct exponents give linearly independent functions.

1. If two distinct nonzero exponents occur in $a,b$, then $A=A'$ forces $c=(L/M)a$, $d=(L/M)b$ after relabeling. In the direction of growth where one of $a,b$ dominates, comparison of the leading squares in $V=V'$ gives $L=M$. Then $a=c,b=d$ and $V=V'$ forces $x=y$ since $a+b$ varies.
2. If $a,b,c,d$ all vary with one exponent, comparison of the coefficients of $T$ in $A=A'$ and $V=V'$ gives $(2-L)x=(2-M)y$. The constant terms of $A=A'$ give $(1-L)x=(1-M)y$. Hence $x=y$.
3. If one radius on each side is constant, say $b,d$, then comparison of $T$ in $A=A'$ and $T^2$ in $V=V'$ gives $L=M$ and $a=c$. Comparison of $T$ in $V=V'$ gives $b+x=d+y$. The constant terms in $A=A'$ give $(1-2L)(x-y)=0$, excluded.
4. Otherwise interchange the sides if necessary so $a,b,c$ vary with the same exponent and $d$ is constant. Comparing $T$ in the two identities gives $(2-L)x=(2-M)(d+y)$. Comparing constants gives
$$
 (1-L)x=(1-M)y+Md,\qquad L(2-L)x^2=M(2-M)(d-y)^2.
$$
Put $q=(d-y)/(d+y)$, so $-1<q<1$. The equations imply
$$
 q^2=\frac{L(2-M)}{M(2-L)},\qquad
 \frac{2(1-L)}{2-L}=\frac{1+(2M-1)q}{2-M}.
$$
Eliminating $L$ gives $(1+q)(1-M(1+q))=0$. Hence $M=1/(1+q)$ and $L=2(1-M)^2$. This says the first shift is the negative square of the second up to inversion, contrary to the coloring.

This exhausts all cases and proves the second bound.

## A graph of distances

A block is specified by an unordered pair of squared radii and a coset of the relative phase in $S^1/\Gamma$ considered up to inversion. The two radii can be equal. A squared distance on a given radius pair determines the coset up to inversion by the cosine law. Thus the label sets of different blocks on the same pair are disjoint.

For each squared radius $a$ with $m_a\ge12$, use a largest class as targets. For every one of the $B$ occupied classes choose one pin and consider the $m_a$ distances to these targets, omitting zero. The list has at least $(m_a-1)/2$ distinct labels and belongs to a single block. For fixed $a$ and a given block, the other radius is determined, and at most two pin classes produce this block since its relative phase is fixed up to inversion. There are at most two choices for which of the block radii is $a$. Keep just the largest distinct-label list in each occurring block. Write $k_b$ for the number of labels in the retained list of block $b$. Then
$$
 W=\sum_b k_b^2\gg B\sum_{a:m_a\ge12}m_a^2,\qquad k_b\ge6.
$$
Also $k_b\ll_r\sqrt n$ by the angular-class bound in [RotationRank.md](RotationRank.md), §4.

Make the squared positive distances the vertices of a graph. For each retained list, choose one realizing relative phase per label, all in a single coset, and connect every pair of labels except for excluded shifts. The shifts excluded at a vertex remove at most three other labels. Consequently each list contributes $\gg k_b^2$ edges. Color each edge occurrence by its shift as above and regard each color separately as a simple graph. By the first bound any pair of labels has bounded multiplicity even before simplification, since the pair of squared radii determines the block given one label. Thus the total number of simple edges in the three graphs is comparable to $W$.

Fix two different vertices $x,y$ and a common neighbor $z$ in one color. There are boundedly many possibilities for the two radius pairs by the second bound. If these pairs are distinct, the coset of the first block is determined by $x$ and its radius pair, and that of the second by $y$ and its radius pair. The unit-equation argument in [RotationRank.md](RotationRank.md), §4, bounds the number of common labels of two such blocks by $O_r(1)$. If both radius pairs are the same, the blocks agree because $z$ determines the coset up to inversion. This latter case contributes at most $\sum_b k_b^3$ ordered triples over all $x,y$.

Counting common neighbors and using Cauchy–Schwarz on degrees across the three graphs gives
$$
 W^2/n\ll_r n^2+\sum_b k_b^3 + W
 \ll_r n^2+\sqrt n\, W.
$$
Here the $W$ term includes repeated endpoints $x=y$. It follows that $W\ll_r n^{3/2}$, as claimed. The second assertion follows by Cauchy–Schwarz since the number of relevant radii is at most $B$.
