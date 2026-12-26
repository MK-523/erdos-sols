# Superlinear distance growth unless a circle contains a positive fraction

**Research draft.** Write $D(P)$ for the number of distinct positive distances of a finite planar point set and $m(P)$ for the largest number of its sites on one circle.

**Proposed theorem.** Along any sequence with $|P|=n\to\infty$, no three collinear and $m(P)=o(n)$, we have
$$
 D(P)/n\longrightarrow\infty .
$$
Equivalently, for each fixed $C$ a positive fraction of the sites must be concyclic if $D(P)\le Cn$. The argument gives no effective starting order. See [Classification.md](Classification.md) for consequences in the linear range.

## Dependencies and relation to prior proposals

The proof below relies on the arguments of [Motion.md](Motion.md), [SpatialTransfer.md](SpatialTransfer.md) and [Center.md](Center.md) transferring the written proof in David Avezzano's [*Distinct distances determined by planar sets in general position*, 20 December 2026](https://hexagonmath.org/pdf/2612.05244v1), abbreviated **A**. It also uses the incidence arguments in [RichCircle.md](RichCircle.md) and [RadiusTradeoff.md](RadiusTradeoff.md). [TransferReview.md](TransferReview.md) audits these uses and gives a shorter alternative for §§1 and 3 below. The transfers still require independent review. A's theorem concerns the extra restriction of no four concyclic sites. The formal verification reported by A does not cover the arguments here.

Yuxuan Zhou describes an earlier large-order proposal in [*Distinct Distances in the Plane and Subsets of Regular Polygons*, §5](https://aixiv.online/pdf/2612.07813). The [working paper under the name Puniru](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/Asymptotic.pdf), denoted **Z**, proposes in [Theorem 1.3](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/Asymptotic.tex#L60-L65) a lower bound $(1-o(1))n$ under $m(P)\le K n^{7/8}$. See also its [review guide](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/REVIEW.md). [Asymptotic.md](Asymptotic.md) gives a shorter conditional deduction of the asymptotic half bound using Z's Theorem 8.1.

Here we give a separate argument aimed at every fixed $C$. We adapt ideas from Z, especially [§§5–6](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/structure/part2.tex#L112-L295) on orders, scales and diffuse limits, and the [mean square argument of §8](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/structure/part2.tex#L653-L695). These build on Yifei Wang's [*On the eventual nonexistence of planar crescent configurations*](https://hexagonmath.org/pdf/2612.02041v1). We give the relevant arguments below. We do not assume Z's theorems, the special deletion property of its selected subset, the isosceles selection, or a bound below one for the distance ratio. In place of the hierarchy of clusters and the full embedding compactness assertion, we use phase ratios of characters on a family of rotations.

## 1. A power bound on circle sizes

Suppose toward contradiction that $D(P)\le Cn$ with fixed $C\ge1$ and $m=m(P)=o(n)$. First we can assume $m\le n^{0.9}$. Otherwise pass to a subsequence with $m>n^{0.9}$. Around the center of a largest circle write $R$ for the number of occupied positive radii, so $R\ge(n-1)/m\to\infty$. By [RadiusTradeoff.md](RadiusTradeoff.md) (1) with $\varepsilon=1/200$ we have $R\le K n/m$ for fixed $K$, since the second term there is $o(m)$. Thus for $\eta=1/(4K)$ at least $n/2$ sites lie on circles of size at least $\eta m$. There are arbitrarily many such circles.

Choose a fixed $L>8C/\eta$ of them as targets. Take all segments from noncentral sites outside these target circles to sites on the targets. The number $S$ of segments is at least $L\eta mn/2$ for large $n$, since $Lm=o(n)$. Group by unordered pairs of radii. Within any one group each length occurs at most $2m$ times, since the source radius is determined and each pin has at most two possible targets. The number of ordered pairs of segments of equal length in different groups is at least
$$
 S^2/(Cn)-2mS\gg nm^2.
$$
Fix two target radii, possibly equal, retaining $\gg nm^2$ comparisons. The two target lists have sizes between $\eta m$ and $m$. Apply [RichCircle.md](RichCircle.md) §§2, 5. Each comparison has $\gg m^2$ independent further choices of targets for the shifts. The angular difference lists have size at most $2Cn+1$, which simply changes the constant in $X=\min(O_C(n),m^2/D)$ there. All other upper bounds in §5 are unchanged, since only pairs of different groups occur. We obtain (3) of that note,
$$
 nm^4\ll n^{o(1)}
 (n^{5/2}m^{9/4}+n^2m^{8/3}+m^4+n^2m^2),
$$
impossible for $m>n^{0.9}$.

Keep sites $x$ with $\sum_d a_{xd}^2\le6n$, with $a_{xd}$ the number of targets at distance $d$ including zero. At least half survive by the perpendicular bisector bound [SpatialTransfer.md](SpatialTransfer.md) (1). Renumber by the surviving size $n$. Apply transfer for real closed fields as in [Z §3](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/setup.tex), preserving distinctness, noncollinearity, all comparisons of squared distances and all four-point circle determinants including zeros in sign. Thus we may work directly on an algebraic realization $P$ satisfying, with changed constants,
$$
 D(P)=O(n),\quad m(P)=O(n^{0.9}),\quad
 \sum_d a_{xd}^2\le C_1 n \quad(x\in P). \tag{1}
$$
Write $z_i=x_i+\mathrm i y_i$ and $w_i=x_i-\mathrm i y_i$ for the coordinates. Take a number field $F\subset\mathbb C$ containing them and $\mathrm i$, enlarged to a normal closure if necessary. Its degree may vary without bound.

## 2. Entropy and a family of rotations

Let $X$ be uniform on $P$. For $G$ independently uniform on any nonempty family of at most $n^2$ direct Euclidean isometries put
$$
 s(G)=H(GX)-\log n,\qquad T=\exp\sup_G(H(G)-4s(G)).
$$
Here direct means orientation preserving, and entropies are in nats. We detail which arguments in [Center.md](Center.md) apply under (1).

* Sections 1–2 there use no three collinear and $D=O(n)$, with §2 assuming $T$ sufficiently large. In particular the number of isometries with at least $a$ hits in $P$, in either sign, is $O(T(n/a)^{12})$ for $2\le a\le n$. Also $T(Q)\ll_\beta T$ on every $Q\subseteq P$ of size at least $\beta n$, for fixed $\beta>0$.
* We have $T\to\infty$. Otherwise restrict to a subsequence where $T$ is bounded. Use §§4–7 of Center.md on this subsequence. In §4 the needed circle cap with exponent less than $0.99$ is provided by (1), also on every fixed positive fraction in its own size. The assignment deletion cost is $O(n^{2.12})$ since $T$ is bounded, within the allowance there. Hence the transfer of A §§3–6 yields (7) of Center.md, say with $s=7/4$. Its §§5–7 need only the linear label bound, no three collinear, this spatial estimate and $T(Q)\ll T$ on the retained population. In particular (10) and the regular length count use $O(n)$ labels. The final inequality $T(1+\log T)^4\gg(\log n)^{3s/8-1/2}$ is impossible. No assumption that $D<n/2$ enters these steps.
* Section 2 there now gives a set $\mathcal A$ of rotations about one center $c$, identified with their multipliers, such that
$$
 |\mathcal A|\asymp T,\qquad
 |\mathcal A^{-1}\mathcal A|=O(T),\qquad s(G)=O(1) \tag{2}
$$
for $G$ uniform on $\mathcal A$. The first two bounds are (4) there. The third is the conditioning estimate following it.

For clarity, $T=O(n^{0.9})$ already follows. For $x\ne c$ and $g\in\mathcal A$ the atom at $gx$ of $GX$ has probability at most $m(P)/(n|\mathcal A|)$. Each possible preimage lies on one circle and determines its rotation uniquely. Every atom has probability at most $1/n$. Averaging the excess self-information $-\log\Pr(GX=u)-\log n$ at $u=GX$ gives $s(G)$ and yields $|\mathcal A|\ll m(P)$.

We repeatedly restrict $\mathcal A$ to a fixed positive fraction and compose on the left by one member's inverse. This preserves (2) with changed constants by entropy concavity and nonnegativity of the increase for the complement. At each use $g$ denotes the rotation and $\lambda_g$ its multiplier, identifying the sets by their natural bijection. Also for any $S\subseteq P$ of size at least $\beta n$, if $X_S$ is uniform on $S$ independently of $G$ then
$$
 H(GX_S)-\log|S|=O_\beta(1).
$$
Indeed conditioning on membership in $S$ costs at most the binary entropy $\log 2$ in comparing the increases. As in [Center.md](Center.md) §1, the excess self-information yields a target of $O_\beta(n)$ sites carrying at least nine tenths of the law of $GX_S$. Cauchy–Schwarz on the target gives
$$
 \#\{(g,h)\in\mathcal A^2:gS\cap hS\ne\varnothing\}
 \gg_\beta |\mathcal A|^2. \tag{3}
$$
In fact for this many pairs $|gS\cap hS|\gg_\beta n$, since the sum of the intersections is $\gg_\beta n|\mathcal A|^2$ and each has size at most $n$.

Apply this to $P$ and fix a first member $g$ for which a positive fraction of $h$ give the large intersections. Replace the family by the resulting $g^{-1}h$, including the identity. Every multiplier lies in $F^\times$ by the ratio of two matched differences of $z$-coordinates. Since some member is nonidentity, $c=(z_{i'}-\lambda z_i)/(1-\lambda)\in F$ from one of its matches $i\mapsto i'$. We have $\bar c\in F$ as well. We may omit a possible site $c$ in arguments about phases or orders, losing at most one site.

Finally the multiplicative group generated by the family has bounded torsion-free rank. Indeed the sum-difference inequality gives $|\mathcal A\mathcal A|\le|\mathcal A^{-1}\mathcal A|^2/|\mathcal A|$. By [Green–Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198), $\mathcal A$ is contained in a coset progression of bounded dimension and size $O(|\mathcal A|)$ in $F^\times$. Its initial element and steps, together with a finite subgroup, suffice as generators for a containing group. Write $d$ for a fixed rank bound.

## 3. A comparison tool for marked assignments

We give the details of the tool used several times below. It follows the method in [Z §§4–6](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/structure/part2.tex#L61-L177), with A §2.5 for the line count. Fix a sign of the isometries. An assignment is a source and its specified image. Two different assignments at a common motion determine that motion uniquely in the chosen sign. Ordered comparisons are pairs of different assignments at a common motion.

For disjoint lists of assignments, one called first and one second, write $k_1(h),k_2(h)$ for their counts at a motion $h$. Suppose there are $\gg n^3$ comparisons using one assignment from each list. Suppose also that the assignments have marks in a fixed Euclidean space such that

* marks of a first and a second assignment at a common motion differ by $o(1)$ uniformly,
* every ball of any radius tending to zero contains $o(n^2)$ assignments uniformly.

Then
$$
 \sum_{h:k_1(h)k_2(h)>0} k_1(h)(k_1(h)-1)\gg n^3. \tag{4}
$$
The same holds on interchanging the lists. Exact equality of marks and maximum fiber size $o(n^2)$ also suffice, using the fibers as bins.

Here are the incidence details. Delete all assignments for motions of either sign with at least $n^{0.995}$ hits in the whole population. There are $O(n^{0.9+0.06})$ such motions by §2. This costs $O(n^{1.96})$ lines and $O(n^{2.96})$ comparisons since each assignment has $O(n)$ partners by (1) and Cauchy–Schwarz on the two rows. As in A §2.5 and [SpatialTransfer.md](SpatialTransfer.md) §2, the point and plane caps are now $n^{0.995}$. The regulus cap is $O(n^{0.9})$ by (1) in the circle case and A's conic bound otherwise. Thus A (2.11) holds for every allowance $M\ge n^{1.99}$, since all caps are $O(\sqrt M)$. The same bin grouping and dyadic summation as in A (2.13) give, for bins of size at most $\theta n^2$, $n^{-0.01}\le\theta\le1$, at most
$$
 O(n^3\sqrt\theta\log(2K)+n^{2.96})
$$
ordered comparisons in the same bin at motions with at most $K$ assignments from that bin. The constants are uniform for this fixed population bound. For approximate marks use cubes of side tending to zero much more slowly than the errors. A uniformly translated grid splits only $o(n^3)$ comparisons in expectation since the total comparison count is $O(n^3)$ by the bisector bound. Choose such a grid. The maximum occupancy allows $\theta=o(1)$. Thus for each fixed $K$ the comparisons with both counts at most $K$ are negligible.

Among the remaining comparisons, those with $k_1=1$ cost $O(n^3/K)$ since $k_2>K$ and $\sum_{h:k_2\ge2}k_2^2=O(n^3)$ by the same bisector bound. Take $K$ sufficiently large. For $k_1\ge2$, those with $k_2=1$ contribute at most the left side of (4), and for $k_2\ge2$ use Cauchy–Schwarz with this last bound on $\sum k_2^2$. This proves (4).

A frequent contradiction to (4) occurs when any two first sources at a participating motion have equal marks with all level sizes $o(n)$, or marks at distance $o(1)$ with maximal occupancy $o(n)$ on shrinking balls. Indeed, if $M_r$ counts ordered such pairs of sites at distance $r$, then
$$
 \sum_r M_r^2=o(n^3). \tag{5}
$$
For exact marks use [SpatialTransfer.md](SpatialTransfer.md) (4) partitioning by equal marks, with each list paired to itself. For approximate marks use a grid at scale just larger than the error and pair each list to all neighboring lists. Both multiplicities are bounded in fixed dimension and the sum of squared list sizes is $o(n^2)$. The unrestricted count on pairs of images has squared sum $O(n^3)$, so Cauchy–Schwarz bounds (4) by $o(n^3)$. One may instead impose the restriction on the images.

## 4. Pairs of orders at a finite place or complex embedding

Write $\zeta_i=z_i-c$, $\omega_i=w_i-\bar c$. At a finite place take the two marks $u_i=-\log|\zeta_i|_v$, $v_i=-\log|\omega_i|_v$. At an embedding $\sigma:F\hookrightarrow\mathbb C$ take $u_i=\log|\sigma\zeta_i|$, $v_i=\log|\sigma\omega_i|$. The two letters $u,v$ below refer to the real marks. The possible central site is always omitted.

**Order claim.** On no subset of size $\gg n$ can both marks spread out along a sequence of places. At finite places spread means all single levels have size $o(n)$ uniformly. At embeddings it means all intervals of length one have size $o(n)$ uniformly.

Suppose both spread out. Split the subset at each median, removing ties. In the embedding case remove a neighborhood of each median of radius tending to infinity sufficiently slowly that only $o(n)$ sites are removed. The two off-diagonal cells have the same size up to $o(n)$. If they have positive limiting proportion along a subsequence they give two sets of size $\gg n$ with strictly opposite orders. Otherwise the low-low and high-high cells both have positive proportion. For a pin in the low-low cell at a finite place, all squared distances to the high-high cell have order $u_i+v_i$. At an embedding use a pin in the high-high cell and the low-low targets instead. The log magnitudes of the embedded squared distances are $u_i+v_i+o(1)$ uniformly, by dominance in both coordinates. By (1) each pin sees $\gg n$ labels into the other cell. Since there are $O(n)$ labels, only boundedly many different sums are possible in the finite case, and boundedly many intervals of length two suffice for all the sums in the embedding case. On a positive fraction with common sum or bounded sum range, split at the median of $u$, again removing ties or a slowly growing neighborhood. This gives the desired opposite orders as well.

Thus choose disjoint sets $B,D$ of sizes $\gg n$ such that across $i\in B,j\in D$, the first coordinate difference is dominated by $i$, the second by $j$. At finite places this means $u_i<u_j$, $v_i>v_j$. At embeddings it means $u_i-u_j,v_j-v_i\to+\infty$ uniformly. The order or log magnitude of the squared distance is $u_i+v_j$ up to uniform $o(1)$ at embeddings and exactly at finite places. There are $\gg n^3$ comparisons of equal cross distances $ij,i'j'$ by Cauchy–Schwarz. Use direct motions with assignments $i\mapsto j'$ and $j\mapsto i'$. The marks $u_i-v_{j'}$ and $u_{i'}-v_j$ agree up to the same kind of error and have the required small occupancies by spread. Apply (4). But the multiplier of a participating motion has order or log magnitude $u_{i'}-u_i$ up to the same error, by taking the ratio of the first-coordinate gaps. Holding the second assignment fixed shows that any two first sources have equal or uniformly close $u$-marks. This contradicts (5), proving the claim.

## 5. Units of uniformly bounded conjugate magnitude

First fix any finite place and consider the multiplier orders of (2). Some level has a fixed positive proportion of the family, uniformly in the place. Otherwise along a sequence all multiplier levels have size $o(|\mathcal A|)$. A positive fraction of sites at a single level of $u$ would contradict (3), since $gS\cap hS\ne\varnothing$ on that set of sites requires equal multiplier orders. The same holds for $v$ because $\bar\lambda=\lambda^{-1}$ for a rotation multiplier in the physical realization. Thus both site marks would spread, contrary to §4.

If any finite valuation is nonzero on the generated group, restrict to a positive fraction at a common level and normalize by a member's inverse. The generated group now lies in the kernel of a nonzero valuation on the old group, so the rank drops. In at most $d$ steps we have only units in the ring of integers of $F$. The argument is uniform for positive-fraction restrictions, since (2)–(3) persist. At any step needing a subsequence one may pass to it, since the contradiction concerns a growing sequence.

Likewise at each embedding some interval of length one contains a uniform positive proportion of the log magnitudes $\ell_\sigma(\lambda)=\log|\sigma\lambda|$. If the maximum proportion tends to zero, (3) rules out a positive fraction in any unit interval of either site mark, since the two log magnitudes of intersecting rotations must differ by at most one. This again contradicts §4.

The $\ell_\sigma$ are real additive functionals on the finitely generated multiplier group, so span a real vector space of dimension $r\le d$. Choose a basis from the finite list maximizing the absolute determinant in any fixed coordinates on this span. Cramer's rule gives coefficients of modulus at most one for every list member in this basis. Restrict successively to positive fractions lying in unit intervals of each of the $r$ basis functions. The interval assertion still holds on each restriction by (2)–(3). After normalizing by a retained member's inverse we obtain
$$
 |\ell_\sigma(\lambda)|\le d
 \quad\text{for all embeddings and all }\lambda\in\mathcal A. \tag{6}
$$
The rank-zero case needs no restriction. The restricted family consists of units and still satisfies (2).

## 6. Many embeddings with diffuse ratios of phases

For nonzero complex $a$ put $\operatorname{ph}(a)=a/|a|$ and write $\chi_\sigma(a)=\operatorname{ph}(\sigma a)$ for $a\in F^\times$. We need many embeddings for which every two phase characters differ diffusely on the multipliers.

First, for some fixed $\epsilon>0$ the maximum number of $\epsilon$-separated characters on $\mathcal A$ tends to infinity, using the supremum distance of complex values. Otherwise along a subsequence a bounded list gives an $\epsilon$-net among the $\chi_\sigma$. Partition $\mathcal A$ according to cells of diameter at most $\epsilon$ of the phase at each representative, and intervals of length $\epsilon$ of the $r$ log magnitudes in the maximizing basis of §5. These are boundedly many classes by (6). Two distinct multipliers $\lambda,\mu$ in one class would have phases at distance at most $3\epsilon$ and log magnitudes differing by at most $d\epsilon$ in every embedding. By (6),
$$
 |\sigma(\lambda-\mu)|\le e^d(3+d)\epsilon<1
$$
if $\epsilon$ is fixed sufficiently small. This contradicts the nonzero integral norm of $\lambda-\mu$. Since $|\mathcal A|\to\infty$, such a pair would exist.

Apply Green–Ruzsa again to the restricted family, whose doubling is bounded by (2). The finite subgroup in a coset progression in $F^\times$ is cyclic, so represent its elements by one more progression coordinate. Thus $\mathcal A$ has positive density in a proper progression
$$
 \mathcal P=\{a_0\prod_{\nu=1}^p a_\nu^{t_\nu}:
            0\le t_\nu<L_\nu,\ t_\nu\in\mathbb Z\},
 \qquad p=O(1).
$$
Write $\chi_\sigma(a_\nu)=\exp(2\pi\mathrm i\,\theta_{\sigma,\nu})$ with phases modulo one. Given a fixed integer $J>0$ we can retain arbitrarily many mutually separated embeddings with
$$
 \max_{1\le\nu\le p} L_\nu
 \|q(\theta_{\sigma,\nu}-\theta_{\tau,\nu})\|_{\mathbb R/\mathbb Z}
 >J \qquad (1\le q\le J,\ \sigma\ne\tau). \tag{7}
$$
Indeed for fixed $\sigma,q$ the forbidden phases at coordinate $\nu$ lie in at most $q$ circular intervals of radius $J/(qL_\nu)$. Cover each by intervals of length $\epsilon/(20(p+1)L_\nu)$ and subdivide also the initial phase $\theta_{\tau,0}$ into intervals of length $\epsilon/(20(p+1))$. The number of boxes is bounded in terms of $J,p,\epsilon$ only. Two characters in one box have supremum distance less than $\epsilon$ on $\mathcal P$, hence at most one member of the original packing is in each box. Greedy choice proves (7). By a diagonal choice we can have both $J$ and the retained list size tending to infinity.

For every distinct pair in the list the uniform law on $\mathcal P$ of $\chi_\sigma/\chi_\tau$ tends to normalized Haar measure on the circle, uniformly in the pair. Indeed each fixed nonzero Fourier coefficient tends uniformly to zero by (7) and the geometric sum bound $1/(2L_\nu\|q(\theta_{\sigma,\nu}-\theta_{\tau,\nu})\|)$ in one coordinate. Approximation by trigonometric polynomials gives the assertion. The law on $\mathcal A$ is dominated by a constant times the law on $\mathcal P$, so arcs of length tending to zero have mass $o(1)$ uniformly in the pair and the arc. This last implication also follows by taking convergent subsequences of arc centers and testing fixed closed neighborhoods.

For sites away from $c$ consider the two phases
$$
 f_\sigma(i)=\chi_\sigma(\zeta_i),\qquad
 g_\sigma(i)=\chi_\sigma(\omega_i).
$$
For distinct columns $\sigma,\tau$ each of $f_\sigma/f_\tau$ and $g_\sigma/g_\tau$ has mass $o(1)$ on any shrinking arc under uniform site measure. Otherwise some set $S$ of $\gg n$ sites has one of these ratios concentrated on a shrinking arc. For the positive fraction of pairs of rotations from (3), write $gx=hy$ with $x,y\in S$. Then
$$
 \frac{(\chi_\sigma/\chi_\tau)(\lambda_g)}
      {(\chi_\sigma/\chi_\tau)(\lambda_h)}
$$
is uniformly near one by taking the phase ratios of the first-coordinate identity about $c$, or its inverse from the second coordinate. This contradicts the small-arc bound on $\mathcal A$ for each fixed $h$.

We can thin the list, still keeping unbounded length, so that for **any** chosen sequence of columns both individual phase laws have only nonatomic weak limits. Here are details of this uniformity. For each integer $k\ge2$ choose $\eta_k>0$ so that eventually all the two-column ratios put mass at most $1/(2k^2)$ in any arc of length $4\eta_k$. This is possible by the shrinking-arc result. For either phase separately, in each column that has an arc of length $\eta_k$ of mass at least $1/k$, choose its site set. Two such sets intersect in proportion at most $1/(2k^2)$ by the ratio bound. For $M$ sets, Cauchy–Schwarz gives $M^2/k^2\le M+M^2/(2k^2)$, so $M\le 2k^2$. Remove these columns for both phases and all $k$ up to a sufficiently slowly increasing cutoff. This proves the asserted thinning. A central site, if present, can be omitted from the probability spaces throughout and reinserted with arbitrary dummy phases at the end.

## 7. Normalizing the columns about the center

We show that on a further list of unbounded size, for each column there are positive real numbers $a_\sigma,b_\sigma$ such that, writing
$$
 Z_i^\sigma=\sigma(\zeta_i)/a_\sigma,\qquad
 W_i^\sigma=\sigma(\omega_i)/b_\sigma,
$$
for a common fixed $\rho>0$ we have
$$
 \begin{aligned}
 &\#\{i:\max(|Z_i^\sigma|,|W_i^\sigma|)>1\}=o(n),\\
 &\#\{i:|Z_i^\sigma|\ge\rho\}\ge\rho n,\qquad
 \#\{i:|W_i^\sigma|\ge\rho\}\ge\rho n. \tag{8}
 \end{aligned}
$$
The exceptional fraction in the first line is uniform in the retained columns.

Start with any sequence of single columns. Write $u_i,v_i$ for the log magnitudes as in §4. Every positive proportion of sites contains, along a subsequence, a positive proportion in a box of bounded side lengths in the $(u,v)$ plane, with moving center. Indeed by §4 some unit interval in one coordinate, say $v$, contains a positive proportion. On these sites if all unit intervals in $u$ have size $o(n)$, split at the median of $u$ leaving a slowly growing gap. For any high pin the low targets have comparable second-coordinate magnitudes with it. Except for a fixed small fraction of sites their second phases stay a fixed distance from the pin phase, uniformly by §6. Thus the pin sees $\gg n$ labels into the low targets with log magnitude $u_i+v_0+O(1)$ where $v_0$ starts the unit interval. Here and below we use (1) for distinct labels. The bound on all labels forbids arbitrarily many high pins with pairwise widely separated $u_i$. This contradiction proves the box assertion, including the case with coordinates interchanged.

Fix one such box with positive mass and bounded sides, and let $(s,t)$ denote its center. From every pin $i$ the log magnitude of the squared distance to a positive proportion of sites in this box is
$$
 \max(u_i,s)+\max(v_i,t)+O(1).
$$
In fact one may exclude small arcs around both pin phases, losing less than half the box by §6. For complex numbers with phases a fixed distance apart their difference is comparable in magnitude to the larger magnitude. Thus by (1) and the linear label bound the displayed sums lie, over **all** pins, in boundedly many intervals of bounded length. This conclusion holds for each fixed sequence of positive-mass boxes.

We now need tightness only in the upward direction. Starting with one positive-mass box, if $u$ is not tight above its first center coordinate $s_1$, then on a subsequence a fixed positive fraction has $u_i-s_1\to+\infty$ uniformly. Here tight above means that for every $\epsilon>0$ a fixed $B$ makes the proportion with $u_i>s_1+B$ at most $\epsilon$ eventually. Apply the box assertion on that escaping population to choose a new positive-mass box with $s_2-s_1\to+\infty$. Continue, with successive centers $(s_j,t_j)$. An infinite continuation would yield, after a diagonal subsequence, $s_{j+1}-s_j\to+\infty$ for every fixed $j$. Preserve the positive lower masses of all fixed boxes and take extended limits of all pairwise differences of the $t_j$ and all pairwise differences of the quantities $s_j+\max(t_j,t_1)$ by further diagonalization.

By the all-pin estimate using box 1, $s_j+\max(t_j,t_1)$ for $j>1$ occupy only finitely many classes modulo bounded differences. Indeed otherwise one could select more pairwise diverging values than the fixed number of covering intervals, and one pin from each of these finitely many boxes gives the contradiction, since each has fixed bounded width. Keep infinitely many $j$ in a single class. For two such indices $j<l$ we have $\max(t_j,t_1)-\max(t_l,t_1)\to+\infty$, so in particular $t_j-t_l\to+\infty$. Fix the first such index $j$. Applying the all-pin estimate instead to box $j$ gives only finitely many classes of $s_l+t_j$ for those later indices $l$, impossible. This proves termination with a first-coordinate scale tight above and a positive proportion within a bounded factor of that scale. Apply the same procedure to the other coordinate, retaining the first conclusion.

Tightness above alone would permit unbounded tails of small fixed mass. We strengthen it to a fixed upper bound outside $o(n)$ sites. Use the first-coordinate terminal box $(s,t)$ and restrict to pins $u_i\ge s$. Group by the boundedly many intervals covering
$$
 u_i+\max(v_i,t)=A+O(1)
$$
as above, with the center $A$ varying with the group and $n$. Pass to subsequences of limiting proportions, omitting negligible groups. Within each remaining group tightness above gives a positive fraction with $0\le u_i-s\le B$ for fixed $B$. If $A-s-t$ stays bounded then $u_i-s$ is already bounded above throughout that group. Otherwise pass to $A-s-t\to+\infty$. Those sites with $0\le u_i-s\le B$ then give a positive-mass box about $(s,A-s)$. Use the all-pin estimate with this new box. For pins of the group we have $v_i\le A-s+O(1)$, so the new sum is $u_i+A-s+O(1)$. Thus $u_i-s$ lies in boundedly many intervals of bounded length. After passage to a subsequence each such interval stays bounded or escapes to $+\infty$. The latter contain only $o(n)$ pins by tightness above. The same proof works for the second coordinate. Exponentiating the two resulting fixed upper offsets added to the respective terminal scales gives (8) for some $\rho>0$, by the positive masses in the terminal boxes.

Finally, the single-column subsequence assertion yields a common $\rho$ for a list of unbounded size on some subsequence. If for each $k$ the number of columns satisfying (8) with $\rho=1/k$ and exceptional fraction at most $1/j(k)$ were eventually bounded for some $j(k)$, choose single columns avoiding these exceptions for the first $k$ tests with $k\to\infty$ slowly. This contradicts the single-column assertion. Hence some $k$ permits unboundedly many columns at every fixed accuracy $1/j$. Diagonalize to obtain the desired lists.

## 8. Two exclusions for a limiting law

We give the short conic and coordinate-line argument of [Z §6, last paragraph of the diffuse limit lemma](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/structure/part2.tex#L286-L294) in this setting. In any single-column weak limit from (8), changing $o(n)$ exceptional entries freely, the nonatomic part gives no mass to
$$
 (Z-a)(W-b)=d,\qquad d\ne0.
$$
Nor can that part give positive mass both to a horizontal and to a vertical complex line. We may translate each coordinate and rescale separately by nonzero complex constants. Differences then satisfy that $Q(\Delta Z,\Delta W)=\Delta Z\Delta W$ is a fixed multiple of the embedded squared length. For direct motions between two matched pairs the first-coordinate gaps transform by a common nonzero multiplier and the second by its inverse. For reversing motions the two coordinates are interchanged in this rule, absorbing the scaling ratio into the multiplier. These statements follow from the physical formulas $z\mapsto\lambda z+t$ and $z\mapsto\lambda\bar z+t$, since the multiplier is determined in $F$ by two hits.

For the conic normalize to $ZW=1$. A diffuse part there yields populations $B,D$ of size $\gg n$ approaching two small compact portions of the conic with errors tending uniformly to zero. Indeed take disjoint small closed neighborhoods on the conic with positive limiting mass and let their ambient neighborhoods shrink sufficiently slowly. Choose the first coordinates near two distinct support values not negatives of each other. Then for $a=Z_i$, $b=Z_j$, $i\in B,j\in D$, the quotients $a/b$ stay in a compact set away from zero and disjoint from its reciprocal, and the limiting first-coordinate laws on the two chosen portions are diffuse. In making this restriction one can select subpopulations converging to restrictions of the diffuse measure. For example approximate the submeasure by its masses on finite continuity partitions of mesh tending to zero, selecting that many sites up to integer rounding and vanishing errors by diagonalization.

Cross labels have embedded scaled values $2-a/b-b/a+o(1)$. For equal distances $ij,i'j'$ this gives $a/b-a'/b'=o(1)$, since the quotient and reciprocal ranges are separated. Use direct motions $i\mapsto j'$, $j\mapsto i'$ with marks $ab'$ and $a'b$. These agree up to $o(1)$, and their limiting laws are diffuse by independence over the two lists, which have nonzero diffuse first coordinates. There are $\gg n^3$ comparisons by Cauchy–Schwarz. The first-coordinate multiplier is
$$
 (a'-b')/(b-a)=-a'/a+o(1).
$$
Fixing the second assignment shows that the first sources at any contributing motion have first coordinates differing by $o(1)$, contradicting (4)–(5).

For the two coordinate lines translate their intersection to zero and take positive populations approaching $(a,0)$ and $(0,b)$ respectively, with $a,b$ diffuse, bounded and away from zero. Equal cross distances give $ab-a'b'=o(1)$. Use reversing motions $i\mapsto i'$ within the first population and $j\mapsto j'$ within the second, assigning marks $a/a'$ and $b'/b$. They have diffuse laws and agree up to $o(1)$. The multiplier of the reversing map is bounded in modulus by taking gaps across the two lists. Thus the images of any two first assignments have first-coordinate gap $o(1)$, since the source second-coordinate gap is $o(1)$. This contradicts the image version of (4)–(5).

## 9. Weak limits of lists of columns

Use the lists from §7, and replace the exceptional site entries in each column by $(0,0)$ for compactness. Keep the original unit phases as separate marks, including at entries now replaced by zero. Pad after the end of each list by zeros and dummy phases. Pass to a weak limit $\beta$ of the distribution of the whole list at a uniform site, in the compact metrizable product. Denote a sample by $x$ and write its coordinate pair and phases at column $j$ as $X_j(x)$ and $F_j(x),G_j(x)$. For every fixed column the replacement affected $o(n)$ sites. The phases agree with those of each nonzero coordinate in the limit, since $Z=|Z|F$, $W=|W|G$ are closed conditions.

For independent $x,y$ of law $\beta$ put
$$
 R_j(x,y)=Q(X_j(x)-X_j(y)),\qquad R=(R_j)_j .
$$
This is the limiting list of values of one distance label. More precisely, on the finite arrays use the exact values before replacement, clipping each complex label value to the disk of radius four by radial projection. Within any fixed first $k$ columns, outside $o(n^2)$ ordered pairs, these agree with the above products from the replaced arrays, since both coordinates have absolute value at most one. The diagonal has probability $1/n$. Pass to a weak limit $\lambda$ of the measures assigning mass $1/n$ per label list including zero. Then
$$
 \operatorname{law}(x,R)\ll\beta\otimes\lambda
 \quad\text{with an }L^2\text{ density}. \tag{9}
$$
Indeed before passage to the limit, on the sites and labels the density is $a_{xd}$ with squared integral $n^{-2}\sum_{x,d}a_{xd}^2\le C_1$. Its bound against continuous tests passes to the limit by Cauchy–Schwarz, giving (9) even if labels merge.

Take a subsequential limit as $j\to\infty$ of $(x,X_j(x),F_j(x),G_j(x))$ and disintegrate over $x$, with conditional marked law $\alpha_x$ and aggregate position law $\mu$. For every bounded measurable test of $x$ and continuous test of the last three marks the integrals converge to the conditional integrals by $L^1(\beta)$ approximation. For independent $x,y$ the same holds with conditional product laws $\alpha_x\otimes\alpha_y$, by approximating tests of $x,y$ by sums of products. The law $\mu$ satisfies (8) in the sense that each coordinate has mass at least $\rho$ at modulus at least $\rho$, by the closed-set bound. It obeys §8 by diagonal choice of single columns from the finite arrays.

**Conditional phases.** Almost every $\alpha_x$ has nonatomic marginals on both phases. Indeed the small-arc estimate in §6 for $F_j/F_l$ is uniform over distinct columns in the limiting lists, by testing open arcs and passing first from the finite arrays. For fixed $l$, take the subsequential limit in $j$ against any continuous test of the ratio, and then take the same subsequential limit in $l$. By the bounded measurable test property and product approximation of continuous functions of two phases, the result is the mixture over $x$ of the ratios of two independent draws from the phase marginal of $\alpha_x$. The small-arc bound implies zero mass at one, so the conditional probability of equality is zero almost surely. Repeat for $G_j/G_l$. In particular, in almost every conditional position law neither coordinate has any atom except possibly at zero. The same holds in $\mu$. Both coordinate marginals of $\mu$ are therefore nonconstant. Its only possible point atom is the origin. This explains why phases are retained even for coordinates that vanish in the limit.

**A conditional identity.** Write $A,B$ for independent positions drawn from $\alpha_x,\alpha_y$ with $x,y$ fixed. For every continuous function $h$ on the disk of radius four the following facts hold almost surely.
$$
 \begin{aligned}
 &\mathbb E[h(Q(A-B))\mid x,y]\text{ is a function of }R(x,y),\\
 &\mathbb E[h(Q(A-B))\mid x,y,A]
   =\mathbb E[h(Q(A-B))\mid x,y]. \tag{10}
 \end{aligned}
$$
For the first, the functions $h(R_j)$ converge weakly against bounded tests of $x,y$ to the given conditional integral. The subspace of $R$-measurable functions is weakly closed in $L^2$. For the second take any continuous $f$ of position and integrate
$$
 [f(X_j(x))-\alpha_x(f)] h(R_j)
$$
against a bounded measurable test of $x,y$. Push the tested measure forward to $(x,R)$. By (9) it has integrable density against $\beta\otimes\lambda$. Approximate that density in $L^1$ by sums of product functions. For each such product the first-list integral tends to zero and the other factor is bounded. On the other hand the two-list limit evaluates this same integral using the conditional product law of $A,B$. A countable dense collection of $f$ proves the second assertion. We need only $h(t)=t,t^2$.

## 10. The final contradiction

Center both coordinates of all the limiting positions at the aggregate mean $p=\int u\,d\mu(u)$ for this section. This leaves (10) unchanged. Write $A=(A_1,A_2)$, $B=(B_1,B_2)$ for the centered variables, $m(x)=\mathbb E[A\mid x]$ and $L_v(u)=v_1u_2+v_2u_1$. By (10) with $h(t)=t$,
$$
 Q(u)-L_{m(y)}(u)
 \quad\text{is constant on the conditional support of }A
$$
for almost every $x,y$. This follows first almost surely in $u$ and then by continuity. For fixed $x$ the set of $v$ giving constancy is closed affine if nonempty, by subtracting at pairs of support points. Thus for almost every $x$ it contains the complex affine span $V$ of the support of the distribution of $m(y)$. This span contains zero by the centering. Hence $Q(A)=q(x)$ is conditionally constant and all $L_v(A)$ for $v\in V$ are conditionally constant.

If $V$ contains $v$ with $v_1v_2\ne0$, each conditional support has at most two points by the line and product equations. By the conditional phase assertion of §9 the only possible atom in the original coordinates is zero, so this would make $\mu$ a point mass. If $V$ is a coordinate line, one coordinate is conditionally constant and equal to the corresponding coordinate of $m(x)$, which is zero in that coordinate. This contradicts nonconstancy of the aggregate marginal. We are left with $V=\{0\}$, so both conditional means vanish.

Suppose $q(x)\ne0$ on a set of positive measure. For almost every such $x$ the conditional support of $A$ is infinite. Otherwise the only possible point is $-p$ by the phase assertion, and zero mean would imply $Q(A)=0$. For almost every $x,y$ we have
$$
 Q(A-B)=q(x)+q(y)-A_1 B_2-A_2 B_1.
$$
The conditional mean of this product value is $q(x)+q(y)$, hence is $R$-measurable. Using (10) for the first and second moments, the conditional centered second moment with the ordinary complex square, given $A$, is independent of $A$. It is
$$
 A_1^2\mathbb E[B_2^2\mid y]+A_2^2\mathbb E[B_1^2\mid y]+2q(x)q(y).
$$
On an infinite support with $q(x)\ne0$ substitute $A_2=q(x)/A_1$. Constancy of this Laurent polynomial forces both coefficients of the nonconstant powers to vanish. By Fubini this proves $\mathbb E[B_1^2\mid y]=\mathbb E[B_2^2\mid y]=0$ for almost every $y$. Thus the centered second moment is $2q(x)q(y)$ and is also $R$-measurable by (10).

In particular $q(x)$ is a root of a monic quadratic whose two coefficients are measurable functions of $R$. This implies the distribution of $q(x)$ is purely atomic. Indeed let $E$ be the complement of its countably many atoms. For each fixed $R$ the set of $x$ with $q(x)\in E$ solving that quadratic has $\beta$-measure zero. Fubini and (9) transfer this zero measure to the joint law of $(x,R)$. Consequently some nonzero $q$ occurs with positive probability under our supposition. The corresponding conditional laws have no point mass except possibly at $-p$ and cannot be concentrated there by zero mean. They give positive diffuse mass to the translated conic $Q(u-p)=q$ in the original coordinates, contradicting §8.

Therefore $q(x)=0$ almost everywhere. The law $\mu$ is supported on the union of a horizontal and a vertical complex line through $p$. It must have positive diffuse mass on each of the two lines. Indeed a line with fixed nonzero coordinate has zero mass by §9, and the only possible point atom is at zero. If the diffuse part were on just one line, that line would have fixed coordinate zero and would also contain the possible atom, contradicting nonconstancy of the marginal. Positive diffuse mass on both lines contradicts §8. This exhausts the cases and proves the proposed theorem subject to the geometric inputs stated above.
