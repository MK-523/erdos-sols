# A quadratic range for odd ramification

**Proposed theorem.** Let $P$ consist of $n\ge2$ points of the Euclidean plane with no three collinear. Suppose that after a similarity its points belong to a subfield of $\mathbb C$ stable under complex conjugation. Assume this field admits a nonarchimedean valuation preserved by conjugation, with conjugation acting trivially on its residue field $F$ of characteristic $p\ge11$. Define
$$
 A=p-\left\lfloor\frac{1+\sqrt{8p-7}}2\right\rfloor.
$$
Then $D(P)\ge\lfloor n/2\rfloor$ in each of the following ranges.

- For every $p\ge11$, take $n<(p-1)\max(11,A)+2$.
- For $p=29$, take $n<(p-1)^2+2$.
- For $p\ge31$, take $n<p(p-1)+2$.

This extends [Odd ramification](OddRamification.md), hereafter called the preceding note. The argument counts how often a pin sees every length available to a target class. The last two ranges also count lists with just one repeat or one omission. The residue field need not be finite.

## Reduction to a line of classes

Use the notation of the preceding note. Suppose a counterexample exists for a fixed $p$ and choose one of least size $n$ under the field hypothesis. We may assume $n<p^2$, since this holds throughout the stated ranges. Deleting a site and using minimality shows that $n$ is even and $k=D(P)=n/2-1$. Normalize the sites so that all coordinates are integral for the valuation and at least two residues occur. Let $a_i=|P_i|$ count sites of residue $i$, $R$ be the support, $r=|R|$ and $a=\max_i a_i$. Write $u$ for the number of lengths within classes, taking the union, and $v=k-u$ for the number across classes. For $d\ne0$, the palette of size $B_d=B_{-d}$ consists of the lengths with residue difference $\pm d$.

By minimality $u\ge\lfloor a/2\rfloor$. The arguments for (3) and (9) of the preceding note give $a<n/2$ and $a\ge u+3$. The strict bound through six sites and the local bound at seven give $a\ge8$. Choose a largest class $i_*$ and a line $H=i_*+\mathbb F_p h$ maximizing $m=\min_{j\in H}a_j$ over $h\ne0$. The proof through (7) in the preceding note gives $m\ge2$, because $V(h')\ge a-m$ for every $h'\ne0$. Here $V(h')=\frac12\sum_z|a_{z+h'}-a_z|$. If $m=2$, a size-two class gives a positive term on the left of (7) while the right side is zero. Thus $m\ge3$. On $H$ we have $f(a_j)=a_j(u+1-a_j)_+\ge m(u+1-a_j)$, so (7) gives
$$
 m\big(p(u+1)-n\big)\le n(m-2)/2,\qquad
 a\le2u+1<3n/p<3p.
$$
These steps use no assumption that $n<8p$.

Group the pins outside $P_{i_*}$ by opposite nonzero differences as in (10) of the preceding note. For a group of $s$ pins with $w$ lengths to $P_{i_*}$, let $I$ count instances of a pin in this group equidistant from two distinct unordered targets in $P_{i_*}$. Cauchy–Schwarz gives
$$
 w+I/a\ge w+\frac s2(a/w-1)\ge\sqrt{2as}-s/2.
$$
Consequently the many-palette estimate (10) strengthens to
$$
 \sum_{\text{groups}}\max\left\{\min(3s,a,2a-s),\,2\sqrt{2as}-2s\right\}\le a-2. \tag{1}
$$
Indeed each summand is bounded by $2(w+I/a)-s$, the palettes are disjoint, and the total outside witness budget is $au$. All summands are nonnegative since $s\le2a$.

For groups on $H$ we have $s\ge2m\ge6$. A size in $[a/3,a]$ is impossible by (1). Let $t$ count the groups on $H$ with $s<a/3$. If $t>0$ then $a>18$. Since $2\sqrt{2as}-2s$ is increasing up to $a/2$, each such group contributes at least
$$
 2\sqrt{12a}-12\ge\sqrt{12a}.
$$
Thus $t\le\sqrt{a/12}$, also true if $t=0$. Every other group on $H$ contributes at least $2a-s$. Counting the mass of the largest class and these latter groups yields
$$
 n\ge a+(p-1-2t)a-(a-2)=(p-1-2t)a+2. \tag{2}
$$

### Avoiding exceptional translations

Suppose $t\ge1$. A permutation pairing each site with another site whose residue differs by an offset $h'$ with $V(h')\ge a$ is impossible. Indeed (4) and (5) of the preceding note would force both $\sum_i a_i L_i\ge n(u+1)$ and $\sum_i a_i L_i\le nu$.

For a translation $h'\notin\mathbb F_p h$, the $p$ lines parallel to $h'$ through labels of $H$ are disjoint. Each contributes to $V(h')$ at least its size at the label of $H$ minus its smallest size. The sum of the smallest sizes is at most $n/p<p$. Consequently
$$
 V(h')\ge\sum_{j\in H}a_j-n/p>a+3(p-1)-p>a.
$$

Within $H$ at most $2t+2$ labels have size less than $2a/3$. Indeed away from the $t$ small groups the sum of all deficits $a-a_j$ is at most $a-2$. Fix a small group with labels $j,k'$ so $a_j+a_{k'}<a/3$. For any translation $h'\in\mathbb F_p h$ with $a_{j+h'},a_{k'+h'}\ge 2a/3$ we have
$$
 V(h')=\sum_z (a_{z+h'}-a_z)_+\ge a_{j+h'}+a_{k'+h'}-a_j-a_{k'}>a.
$$
Thus at most $4t+4$ translations have $V(h')<a$, including zero. Each site has at most $(4t+4)a$ forbidden partners. If $p\ge10t+9$, then (2) gives $n>2(4t+4)a$. The bipartite graph of allowed pairs between two copies of $P$ has minimum degree greater than $n/2$ and hence a perfect matching. For Hall's condition, any nonempty set of at most $n/2$ left vertices has at least that many neighbors, and any larger set has every right vertex as a neighbor. This gives the impossible permutation.

It remains to treat $p\le10t+8$. Here $a<3p\le30t+24$. If $t\ge2$ then $a\ge12t^2\ge48$, so each small group contributes at least $2\sqrt{12a}-12\ge\sqrt{27a}$. Therefore $a\ge27t^2$, contradicting $a<30t+24$. If $t=1$, then $p\le18$, $A\le12$ and $n\ge19(p-3)+2>(p-1)\max(11,A)+2$. Hence this case already lies outside the claimed ranges. We may now assume throughout that
$$
 t=0,\qquad n\ge(p-1)a+2. \tag{3}
$$

## Counting complete lists

For $x\in P_i$ and a different occupied class $P_j$, write $T(x,j)$ for the number of distinct distances from $x$ to $P_j$. Call the pair $(x,j)$ a list. Its cost is the sum of two nonnegative integers
$$
 a_j-T(x,j),\qquad B_{j-i}-T(x,j).
$$
The first counts repeats, the second unused available lengths. The cost vanishes exactly when $a_j=T(x,j)=B_{j-i}$. Call this a complete list.

The total number of repeats is at most $nu-\sum_i f(a_i)$ by the outside witness bounds (1) of the preceding note. For a fixed $x\in P_i$, the total of the second integers is at most the total of the first ones plus $2v-(n-a_i)$. Thus the total cost is at most
$$
 2nu-2\sum_i f(a_i)+\sum_i a_i(2v-n+a_i)
 =\sum_i \big(a_i(a_i-2)-2f(a_i)\big). \tag{4}
$$
All sums over source classes below use occupied labels. If $G_i$ counts the complete lists from $P_i$, the cost is at least $\sum_i (a_i(r-1)-G_i)$. Thus
$$
 \sum_i G_i\ge \sum_i a_i(r+1-a_i). \tag{5}
$$

Suppose $a<p$. The centroid $c_j$ of $P_j$ has residue $j$, since $a_j$ is invertible in the valuation ring. The centroids are therefore distinct. For a fixed source class $P_i$ each complete list $(x,j)$ satisfies
$$
 a_j|x-c_j|^2+\sum_{y\in P_j}|y-c_j|^2
 =\sum_{\ell\text{ in the palette for }j-i} \ell^2.
$$
Thus all such pins $x$ lie on a single circle centered at $c_j$, allowing a singleton or empty set. For distinct targets $j,j'$ these circles meet in at most two points. Writing $g_x$ for the number of complete lists from $x\in P_i$, this gives
$$
 \sum_{x\in P_i}g_x(g_x-1)\le2(r-1)(r-2).
$$
By convexity, with $s=a_i$ and $z=G_i/s$, we have $sz(z-1)\le2(r-1)(r-2)$.

If $a<A$, then $(r-a)(r-a-1)>2r-2$. This holds first at $r=p$ by the definition of $A$, and then by monotonicity of the difference. For each occupied size $s\ge2$ we therefore have
$$
 s(r+1-s)(r-s)-2(r-1)(r-2)
 =(s-2)\big((r-s)(r-s-1)-2r+2\big)\ge0,
$$
strictly when $s>2$. Since $r+1-s>1$, the convexity bound yields $z\le r+1-s$, strictly for $s>2$. For $s=1$ the same strict bound follows by $G_i\le r-1$. Summing contradicts (5), since some size is at least eight. This proves $a\ge A$, including the automatic case $a\ge p$, and (3) yields $n\ge(p-1)A+2$.

## The quadratic range for $p\ge29$

Suppose $a\le p-2$ for $p=29$, or $a\le p-1$ for $p\ge31$. We know $a\ge A\ge21$. Hence $u\ge11$ by the strict small-order result of the preceding note for $a=21$ and by minimality for $a\ge22$.

For a fixed source class $P_i$, call a target $P_j$ with $j\ne i$ eligible if $c=a_j$ and $b=B_{j-i}$ satisfy $|c-b|\le1$ and $p\nmid b$. An ineligible list costs at least one, since $c<p$. Call an eligible list almost complete if its cost is at most one. Write $h_i$ for the number of eligible targets and $G_i'$ for the number of almost complete lists from $P_i$. The total cost from $P_i$ is at least
$$
 a_i(r-1-h_i)+2(a_i h_i-G_i').
$$
Consequently (4) yields
$$
 \sum_i G_i'\ge\sum_i a_i\left(\frac{r+1+h_i-a_i}{2}+(u+1-a_i)_+\right). \tag{6}
$$

### A polynomial test

For an eligible target $P_j$, denote the length palette by $\mathcal L$ and define, in two independent variables,
$$
 M_k(X,Y)=\sum_{z\in P_j}\big((X-z)(Y-\overline z)\big)^k-\sum_{\ell\in\mathcal L}\ell^{2k},\qquad k=1,2.
$$
For $X=x$, $Y=\overline x$ these are differences of power sums of squared lengths. For an almost complete list the multiset of squared lengths to $P_j$ agrees with the squared palette if $b=c$. If $c-b=\epsilon=\pm1$, just one entry has been added or removed. Thus every almost complete list satisfies $F_j(x,\overline x)=0$, where
$$
 F_j=\begin{cases}
 M_1,&c=b,\\
 M_2-\epsilon M_1^2,&c-b=\epsilon=\pm1.
 \end{cases}
$$
These polynomials have integral coefficients for the valuation after normalization. Put $Q_j=(X-j)(Y-j)-(i-j)^2$ over the residue field. Since each squared length in the palette reduces to $(i-j)^2$, reduction sends $F_j$ respectively to
$$
 cQ_j\qquad\text{or}\qquad -\epsilon bc Q_j^2.
$$
Neither coefficient vanishes. The degree of $F_j$ in each variable is $d_j=1$ or $2$.

For two distinct eligible targets $j,j'$, at most eight sites $x\in P_i$ can pass both tests. To see this, form the matrix of the linear map in the variable $Y$
$$
 (U,V)\longmapsto UF_j+VF_{j'},
 \qquad \deg_Y U<d_{j'},\quad \deg_Y V<d_j,
$$
into polynomials of degree less than $d_j+d_{j'}$, using monomial bases. Its determinant is a polynomial in $X$ of degree at most $2(d_j+d_{j'})\le8$. After reduction the two input polynomials $F_j,F_{j'}$ are relatively prime in $F(X)[Y]$, since their unique roots
$$
 j+\frac{(i-j)^2}{X-j},\qquad j'+\frac{(i-j')^2}{X-j'}
$$
are different rational functions. Thus the reduced map is injective by the degree bounds, and the determinant is nonzero. At any common pin $x$, specializing $X=x$ gives a map whose image vanishes at $Y=\overline x$, so the determinant vanishes. Distinct sites have distinct complex coordinates $x$, proving the assertion.

### Counting almost complete lists

For a source class of size $s=a_i$, put $h=h_i$, $z=G_i'/s$. Counting ordered pairs of almost complete targets at a common pin as before, now with eight in place of two, gives
$$
 sz(z-1)\le8h(h-1).
$$
We claim
$$
 z<L=\frac{r+1+h-s}{2}+(u+1-s)_+,
$$
contradicting (6) after summation. For $h\le1$ this follows from $z\le h$ and $r+1-s\ge2$. For $h\ge2$, write $L=(h+C)/2$ with $C\ge2$ independent of $h$. The ratio
$$
 \frac{L(L-1)}{h(h-1)}
 =\frac14\left(1+\frac C h\right)\left(1+\frac{C-1}{h-1}\right)
$$
decreases with $h$. To prove $sL(L-1)>8h(h-1)$ it therefore suffices to take $h=r-1$.

For $s\le8$, we have $L\ge h+1$ directly from $u\ge11$, giving the claim without this comparison. For $s=9,10,11$ at $h=r-1$, we have $L\ge r+12-3s/2$, giving $sL(L-1)>8(r-1)(r-2)$. At $r=29$ the lower bounds on the left are respectively $6558.75,6500,6333.25$, all exceeding $6048$, and the differences increase with $r\ge29$.

For $12\le s\le r-2$, it suffices at $h=r-1$ to use $L\ge r-s/2$. The expression
$$
 s(r-s/2)(r-s/2-1)-8(r-1)(r-2)
$$
is concave in $s$ on this interval. At its endpoints it equals $4r^2-132r+488$ and $(r-2)(r^2-30r+32)/4$, respectively, both positive for $r\ge29$. If $s=r-1$, then $r\ge31$ by the assumed size range, and the same expression equals $(r-1)(r^2-32r+63)/4>0$. This proves the claim.

The contradiction proves $a\ge p-1$ for $p=29$, and $a\ge p$ for $p\ge31$. Applying (3) proves the two stronger ranges.

## A uniform lower bound of $11(p-1)+2$ for the size of a least counterexample

It remains to prove the uniform part of the first range. Suppose $n<11(p-1)+2$. By (3), $8\le a\le10$. For $a=8,9$ the preceding note gives $u\ge5$ by the strict bound, and for $a=10$ the inductive half bound suffices. Therefore
$$
 5\le u\le a-3.
$$

### No sites outside the line

Write $N=\sum_{j\in H}a_j=pa-D$ and $e=n-N$. Since all groups on $H$ have size greater than $a$, (1) gives $0\le D\le a-2$. Thus $N\ge8p-6$ and $e<3p-3<N/2$.

If $i\notin H$, the $p$ differences from $i$ to the labels in $H$ are distinct even up to sign. Indeed two distinct labels would otherwise have midpoint $i$. For each such outside pin, $L_i\ge N-v$, whereas within $H$ we have $L_i\ge2u+2-a$. By (4) of the preceding note,
$$
 e(N-v)+N(2u+2-a)\le nu,\qquad
 e(N-e+2)\le2(a-u-2)N.
$$
Consequently $e<4(a-u-2)\le12$.

Suppose $e>0$. The $p$ outside differences just discussed give at least $p$ lengths unused on $H$, because none of the differences lies in the direction of $H$. For the largest target on $H$, each group of pins on $H$ has at least $2a-D$ members. Each such group with palette size $w$ uses at least $(2a-D)(a-w)_+$ outside witnesses. Summing gives
$$
 k\ge u+p+(p-1)a/2-au/(2a-D)\ge p+(p-1)a/2.
$$
This implies $e\ge2p+2-a+D\ge14$, a contradiction.

### The last three sizes

Now $n=pa-D$, so $D\equiv a\pmod 2$. For the $(p-1)/2$ unsigned nonzero directions $d$ on the line let
$$
 \Delta=\sum_d(a-B_d)=u+1-(a-D)/2,\qquad
 J=\sum_d(B_d-a)_+.
$$
The total positive shortage is $\Delta+J$. Each largest target uses at least $(2a-D)(\Delta+J)$ witnesses in the directions with shortages. Thus the remaining witness budget per largest target is at most
$$
 S=au-(2a-D)(\Delta+J)\ge0. \tag{7}
$$

Consider the graph on the $p$ labels whose edges are exactly the directions with $B_d=a$. It is regular of degree at least $q=p-1-2(\Delta+2J)$. Indeed the number of directions with shortages is at most $\Delta+J$ and the number with surpluses at most $J$. Let $M$ be the number of labels of size $a$, so $M\ge p-D$. For each of these largest labels $i$, let $t_i$ count its neighbors of size $a$. Then $t_i\ge q-D$.

For a fixed source $i$ of size $a$, pair its $t_i$ target neighbors arbitrarily into $\lfloor t_i/2\rfloor$ disjoint pairs. For each pair of targets at most two of the $a$ pins can have complete lists to both, by the centroid-circle argument, since $a<p$. Each incomplete list costs at least one witness in its own target because the palette size equals the target size. Summing these costs over all sources does not duplicate any counted witness, and uses only directions with $B_d=a$. Hence
$$
 (a-2)\sum_{i:\,a_i=a}\lfloor t_i/2\rfloor\le MS. \tag{8}
$$

The table lists all possibilities in (7) using $5\le u\le a-3$, $0\le D\le a-2$, $D\equiv a\pmod 2$ and $J\ge0$. The last column uses $p\ge11$. These entries can be checked by substituting each of the five or fewer possible $D$ values for each $a,u$.

| $a$ | $u$ | $D$ | $J$ | $S$ | Lower bound for $t_i$ |
| --- | --- | --- | --- | --- | --- |
| 8 | 5 | 0 | 0 | 8 | 6 |
| 9 | 5 | 1 | 0 | 11 | 5 |
| 9 | 5 | 3 | 0 | 0 | 1 |
| 9 | 6 | 1 | 0 | 3 | 3 |
| 10 | 5 | 0 | 0 | 30 | 8 |
| 10 | 5 | 0 | 1 | 10 | 4 |
| 10 | 5 | 2 | 0 | 14 | 4 |
| 10 | 5 | 4 | 0 | 2 | 0 |
| 10 | 6 | 0 | 0 | 20 | 6 |
| 10 | 6 | 0 | 1 | 0 | 2 |
| 10 | 6 | 2 | 0 | 6 | 2 |
| 10 | 7 | 0 | 0 | 10 | 4 |

Except for the rows $(a,u,D)=(9,5,3),(10,5,4)$ the last column gives $(a-2)\lfloor t_i/2\rfloor>S$, contradicting (8). In the two exceptional rows the graph is regular of degree at least four, and $M\ge p-4\ge7$. Counting edges incident to the $p-M$ other labels shows
$$
 \sum_{i:\,a_i=a}t_i\ge4(2M-p)\ge4(M-4)\ge12M/7.
$$
Thus $\sum_i\lfloor t_i/2\rfloor\ge 5M/14$ on the largest labels, giving at least $7\cdot5M/14>2M$ on the left of (8). This is impossible as $S\le2$, proving the uniform bound.
