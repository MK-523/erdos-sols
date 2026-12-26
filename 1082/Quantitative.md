# An explicit decrease of the rich-circle exponent

**Proposed result.** Set $\sigma=10^{-10}$. For all sufficiently large $n$, if $n$ distinct planar points contain at least $n^{6/7-\sigma}$ on one circle, they determine at least $\lfloor n/2\rfloor$ positive distances. Collinear triples are allowed. The starting value of $n$ is not computed.

This is a quantitative version of the inverse argument. It uses the incidence setup in [RichCircle.md](RichCircle.md) and the notation and active-pair selection in [Inverse.md](Inverse.md). It replaces the two scales in that argument by a single count using pairs that are good in both directions. The numerical saving is small and intended to make the asymptotic claim precise.

## 1. A single scale for the inverse argument

Suppose there is a sequence of counterexamples with $n\to\infty$ and $m\ge n^{6/7-\sigma}$. From the preliminary incidence bound, $m\le n^{6/7+o(1)}$, hence $m=o(n)$. As before put $t=m^2/n$. Retain the target subset $A$ of size $\gg m$ on which each point has at least $\gamma n$ active sources. All constants implicit in $\ll$ or $\gg$ below are uniform along this sequence. The subpower factors $n^{o(1)}$ absorb any fixed constants, dyadic logarithmic losses and the arbitrarily small fixed exponent in Sharir–Zahl, as in the preliminary argument.

Use the definitions
$$
 h=p-q,\quad i=(r,q-b),\quad T_{(r,u)}=A\cap(B_r+u),\quad U_h=A\cap(A-h),
$$
$$
 R_i=|T_i|,\qquad D_h=|U_h|,\qquad C_{i,h}=|T_i\cap U_h|.
$$
Here $p,q\in A$ are angles on the chosen target circle and $b\in B_r$ is a source angle. Put $L=n^{15\sigma}$. As in the inverse argument call a triple typical when $C_{i,h}\ge t/L$ and $R_i,D_h\le tL$. Call $(p,q)$ good if at least $\gamma n/2$ active sources yield typical triples.

To make the powers explicit, the proportion of bad pairs relative to $m^2$ is at most
$$
 n^{o(1)}\left(
 \frac{n^{3/2}}{m^{7/4}}L^{-1/8}
 +\frac{n}{m^{4/3}}+\frac1n+\frac{n}{m^2}
 \right).
 \tag{1}
$$
Indeed each bad pair gives at least $\gamma n/2$ atypical active triples. Each such triple gives $\gg m^2$ shifted equalities with other labels by activity and the free choice of a second shift. Divide the weighted incidence bound in [RichCircle.md](RichCircle.md), equation (3), by $nm^4$. The first term gains the factor $L^{-1/8}$ from the dyadic calculation preceding (I) in [Inverse.md](Inverse.md). That calculation uses only $t=m^2/n$ before substituting an asymptotic order for $m$.

In (1) the first exponent is at most $7\sigma/4-15\sigma/8=-\sigma/8$, before the $o(1)$ loss. The other three exponents are at most $-1/7+4\sigma/3$, $-1$, and $-5/7+2\sigma$. All are strictly negative. Hence there are $\gg m^2$ ordered pairs good in both directions.

## 2. Energy by counting forward and reverse witnesses together

Let
$$
 \mathcal I=\{i:t/L\le R_i\le tL\},\qquad
 \mathcal I_h=\{i\in\mathcal I:C_{i,h}\ge t/L\}.
$$
The elementary counts $\sum_i R_i\le nm$ and $\sum_i C_{i,h}\le nD_h$ give
$$
 |\mathcal I|\le Lnm/t,\qquad |\mathcal I_h|\le nD_h L/t.
$$
Consider all triples $(h,i,j)$ with $0<D_h\le tL$, $i\in\mathcal I_h$ and $j\in\mathcal I_{-h}$. For such a triple put $Z_{hij}=|T_i\cap(T_j-h)|$. Each pair $(p,q)$ good in both directions supplies $\gg n$ distinct choices of $i$ from the forward witnesses and independently $\gg n$ choices of $j$ from the reverse witnesses. Indeed at given $q$ the index $(r,q-b)$ determines the source. Then $q\in T_i$ and $p=q+h\in T_j$. For fixed $(h,i,j)$, distinct contributing pairs have distinct $q$. Therefore
$$
 \sum_{h,i,j} Z_{hij}\gg n^2m^2.
$$
Since $D_{-h}=D_h$ and $\sum_h D_h\le m^2$, the number of triples in the sum is at most
$$
 \sum_{h:0<D_h\le tL}(nD_hL/t)^2\le n^2m^2 L^3/t.
$$
Cauchy–Schwarz yields $\sum_{h,i,j} Z_{hij}^2\gg n^2m^2t/L^3$. There are at most $(Lnm/t)^2$ ordered pairs $(i,j)$. For some fixed pair, the set $V=T_i\cup T_j$ thus satisfies
$$
 t/L\le M:=|V|\le 2tL,\qquad
 E(V):=\sum_h |V\cap(V-h)|^2\gg t^3/L^5.
$$
In particular $E(V)\gg M^3/L^8$. Set $K=n^{125\sigma}$. Since $L^8=n^{120\sigma}$ and $n^{5\sigma}\to\infty$, we have $E(V)\ge M^3/K$ for all sufficiently large members of the sequence.

## 3. An explicit small-doubling subset

We include a short dependent-random-choice proof to specify the losses. Set $\delta=1/(2K)$. Let $D$ consist of the angular differences of elements of $V$ with at least $\delta M$ ordered representations. Then $|D|\le M/\delta$. The contributions of differences outside $D$ to $E(V)$ sum to at most $\delta M^3$. Since each difference has at most $M$ representations, at least $\delta M^2$ ordered pairs have difference in $D$.

Make the bipartite graph on two copies of $V$ with edges $x\sim y$ when $x-y\in D$. For two left vertices call the ordered pair deficient if they have fewer than $\epsilon M$ common neighbors, where $\epsilon=\delta^2/100$. Take the neighborhood $U$ of a uniformly random right vertex. Then $\mathbb E|U|^2\ge\delta^2M^2$ and the expected number $J$ of deficient ordered pairs in $U^2$ is at most $\epsilon M^2$. Thus one choice has
$$
 |U|^2-50J\ge\delta^2M^2/2.
$$
Delete the elements of $U$ with more than $|U|/4$ deficient partners in $U$, and call the remainder $W$. Since $J\le|U|^2/50$, fewer than a tenth of the elements are deleted and $|W|\ge\delta M/4$.

For $x,y\in W$ there are at least $|U|/2$ choices of $z\in U$ having a nondeficient pair with each. Choose $u$ adjacent to both $x,z$ and $v$ adjacent to both $z,y$. This yields at least $\delta\epsilon^2 M^3/4$ ordered representations
$$
 x-y=(x-u)-(z-u)+(z-v)-(y-v)
$$
by four elements of $D$. For fixed $x,y$ the four differences determine $u,z,v$, so all representations counted are distinct. Thus
$$
 |W-W|\le\frac{4|D|^4}{\delta\epsilon^2 M^3}
 \le 4\cdot10^4\delta^{-9}M
 \le 16\cdot10^4\delta^{-10}|W|.
$$
Lift $W$ to $W_0\subset[0,2\pi)$ using one representative per angle. Each difference has at most two lifts, so for all sufficiently large $n$ we have
$$
 |W_0-W_0|\le K^{12}|W_0|,\qquad |W_0|\ge M/K^2.
$$
Indeed $K\to\infty$, and the constant multiplying $K^{10}$ in the difference estimate is fixed.

This gives $|W_0+W_0|\le K^{24}|W_0|$. For completeness choose nonempty $X\subseteq-W_0$ minimizing $a=|X+W_0|/|X|$, so $a\le K^{12}$. For finite $C$ one has $|X+W_0+C|\le a|X+C|$ by adding members $c$ of $C$ one at a time. If $X'\subseteq X$ consists of those $x$ for which $x+c$ was covered earlier, then $X'+W_0+c$ was covered earlier as well. The increase on the left is at most $|X+W_0|-|X'+W_0|\le a(|X|-|X'|)$, with the empty case immediate. Use $C=W_0$ and $|W_0+W_0|\le |X+W_0+W_0|$.

## 4. Tracking the rank and intersection bound

The finitely generated subgroup of $\mathbb R$ generated by $W_0$ is isomorphic to some $\mathbb Z^D$. Apply [Gowers–Green–Manners–Tao, Theorem 1.3 and footnote 2](https://arxiv.org/pdf/2311.05762), which gives $C_1=220$ and $C_2=40/\log 2$ with natural logarithms. For doubling at most $K^{24}$ this supplies a subset of size at least
$$
 (K^{24})^{-110}|W_0|\ge M K^{-2642}
 \ge n^{5/7-(17+125\cdot2642)\sigma}> n^{0.7}
$$
in an affine subspace of dimension at most $60\log(K^{24})=180000\sigma\log n$. Its differences, being integer vectors, generate a subgroup of rank at most that dimension. Mapping back and exponentiating gives more than $n^{0.7}$ points on the target circle in a single coset of a multiplicative subgroup of the unit circle of rank $d\le180000\sigma\log n$.

For the angular list intersections of the inverse argument use [Amoroso–Viada, Theorem 6.2](https://iris.unito.it/retrieve/handle/2318/1944876/1212223/Duke5.pdf), which bounds nondegenerate solutions in $l$ variables in a subgroup of rank $r$ of the product torus by $(8l)^{4l^4(l+r+1)}$. Here $l\le4$, $r\le2d$. The monomial substitution described in [Inverse.md](Inverse.md) has at most two preimages, and each of at most ten vanishing pairs gives at most four degenerate solutions. We can therefore use the uniform intersection bound
$$
 C=40+2\cdot32^{1024(5+2d)}.
$$
Consequently
$$
 \frac{\log C}{\log n}\le
 2048\cdot180000(\log32)\,\sigma+o(1)<0.13
$$
for sufficiently large $n$, since $\log32<3.5$ and $\sigma=10^{-10}$. The constant terms in $\log C$ contribute only $O(1/\log n)$.

Finally [Zhou, Theorem 3.1](https://aixiv.online/pdf/2612.07813) bounds the population of any such coset on one circle in a counterexample by
$$
 \frac54\sqrt{C(2k+1)}\le \frac54 n^{0.565}<n^{0.7}
$$
for sufficiently large $n$. The contradiction proves the claim. A sufficiently large absolute multiplier in front of $n^{6/7-\sigma}$ covers the finitely many smaller orders as well.

