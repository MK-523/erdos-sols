# The asymptotic half bound via rich rotations

**Conditional research draft.** Let $D(P)$ denote the number of distinct positive distances in a finite planar point set. Subject to the inputs specified below, we obtain
$$
 D(P)\ge\lfloor |P|/2\rfloor
$$
for all sufficiently large $|P|$ if no three points are collinear. The starting order is ineffective. In particular this leaves the all-orders assertion of [Erdős 1082(i)](https://www.erdosproblems.com/1082) open.

## Status and inputs

* Yuxuan Zhou already describes this large-order conclusion in [*Distinct Distances in the Plane and Subsets of Regular Polygons*, §5, pp. 5–6](https://aixiv.online/pdf/2612.07813). The [working paper under the name Puniru, 16 December 2026](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/Asymptotic.pdf), denoted **Z**, proposes a stronger [Theorem 1.3](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/Asymptotic.tex#L60-L65) for sets with at most $K N^{7/8}$ points on each circle. Its [review guide](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/REVIEW.md) explains the separate circle arguments and the proposed equality classification. Both the earlier proposal and the present route require independent review.
* The geometric input here is the proposed estimate (1) and the entropy and motion estimates of [Center.md](Center.md). This includes its dependencies on [Motion.md](Motion.md), [SpatialTransfer.md](SpatialTransfer.md), [RichCircle.md](RichCircle.md), [Inverse.md](Inverse.md) and the written arguments of David Avezzano, [*Distinct distances determined by planar sets in general position*, 20 December 2026](https://hexagonmath.org/pdf/2612.05244v1), denoted **A**. In particular A §§2–7 enter through the modifications in those notes. A's main theorem has different hypotheses. Its formal verification does not cover these modifications.
* From Z we use [Lemma 2.1](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/core.tex#L11-L27), the [realization setup in §3](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/setup.tex), and two conclusions of [Theorem 8.1](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/structure/part2.tex#L636-L642) on normalized complex embeddings. The short proof at finite places also uses [Theorem 5.1](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/structure/part2.tex#L112-L118). Section 5 below gives a substitute for this last application. The inputs from Z are substantial. In particular the proof of Theorem 8.1 uses results earlier in Z and develops ideas of [Yifei Wang](https://hexagonmath.org/pdf/2612.02041v1).

The deduction here replaces Z's later height argument by the following observation. A family of rotations with bounded entropy increase and unbounded size yields many algebraic unit multipliers realizing large partial symmetries. Compactness of the embedded coordinate arrays bounds the number of those multipliers independently of the degree of the field. We use neither the holomorphic charts later in Z §8 nor Z §§9–16. We make no claim here to have verified all the cited inputs or proved the stronger structure and equality assertions of Z.

## 1. From counterexamples to an algebraic population

Suppose $P_0$ runs through a sequence of counterexamples of orders $N\to\infty$. By [RichCircle.md](RichCircle.md) every circle contains $O(N^{6/7+1/100})$ sites, hence $O(N^{7/8})$.

Take $\rho_0=1/2$ and $\kappa_0=3/4$ in Z Lemma 2.1. After a subsequence take its full selected subset $Q\subseteq P_0$ of size $n\gg N$. In particular $D(Q)\le Cn$ and, writing $a_{xd}$ for the number of points of $Q$ at positive distance $d$ from $x$,
$$
 \sum_d a_{xd}^2\le Cn\quad(x\in Q). \tag{1}
$$
We keep the rare-label and deletion conditions of the lemma as well, so that the hypotheses for Z's embedding results hold.

For any population $S$ of size $m$ use the parameter
$$
 T(S)=\exp\sup_G\{H(G)-4s_S(G)\},\qquad
 s_S(G)=H(GX)-\log m ,
$$
where $X$ is uniform on $S$ and $G$ is independently uniform on a nonempty set of at most $m^2$ orientation-preserving Euclidean isometries. Entropies are in nats. By [Center.md](Center.md), (1), (3) and the end of §3 there,
$$
 T(Q)\asymp T(P_0)\to\infty,\qquad T(Q)\ll\sqrt n .
$$
The comparison with $P_0$ matters because $Q$ itself need not violate the half bound.

As in Z §3, apply a similarity sending two sites of $Q$ to $0,1$, and realize the same finite sign conditions by real algebraic coordinates. Include all squared distance comparisons, distinctness, noncollinearity, and all four-point circle determinants including their zeros. Existence follows by transfer for real closed fields. One can choose the realization within one of the height infimum as in Z. Denote the realized set by $P$, put $z_i=x_i+\mathrm i y_i$, $w_i=x_i-\mathrm i y_i$ for its sites, and take a number field $F$ containing all the coordinates and $\mathrm i$. We can enlarge to a normal closure. The multiplicity data and the same $O(n^{7/8})$ circle cap hold for $P$.

We check that
$$
 T=T(P)\asymp T(Q). \tag{2}
$$
For a fixed $\delta>0$ call an isometry $\delta$-rich if it sends at least $\delta n$ sites into the population. The number of such motions, counting both orientations, is unchanged by this realization for large $n$. Indeed any matching of at least three sites is induced by an isometry precisely when the corresponding pairwise distances agree, and the isometry is then unique by noncollinearity. Thus the maximal matchings under inclusion with at least $\delta n$ hits correspond exactly in the two realizations. By [Center.md](Center.md) §1 the count is at most $O_\delta(T(S))$ and for some fixed $\delta>0$ it is at least a constant times $T(S)$, for $S=P,Q$. Those estimates only need no collinear triples and $D(S)=O(n)$. Taking the smaller of the two possible richness thresholds proves (2).

## 2. A family of algebraic rotations

Apply [Center.md](Center.md) §§1–2 and the first paragraph of §3 to **the realized set** $P$. Up to that point the assumptions are $D(P)=O(n)$, no three collinear and $T$ sufficiently large. We use the conclusion through (4) there, followed by the bounded-rank extraction, without applying the later half-bound argument to $P$. Consequently there is a family $\mathcal A$ of rotations around a common center $c$ such that
$$
 |\mathcal A|\asymp T,\qquad s_P(G)=O(1), \tag{3}
$$
for $G$ uniform on $\mathcal A$. Ratios of their complex multipliers belong to a subgroup of $\mathbb C^\times$ of torsion-free rank at most a fixed $d$. Center.md obtains this using [Gowers–Green–Manners–Tao, Theorem 1.3](https://arxiv.org/pdf/2311.05762) on a lift of the angles. Restricting to any fixed positive proportion preserves (3), with changed constants. Indeed entropy is concave and the increase for any nonempty subfamily is nonnegative by conditioning on its sampled rotation. A fixed left composition also preserves the increase.

We will use the following consequence of (3) twice. At least a fixed positive proportion of ordered pairs $g,h\in\mathcal A$ have $g^{-1}h$ rich at some fixed threshold. To see this, atoms of $GX$ have probability at most $1/n$, where $X$ is uniform on $P$ and independent of $G$. The nonnegative random variable $-\log\Pr(GX=u)-\log n$ evaluated at $u=GX$ has bounded mean. There is thus a set $B$ of $O(n)$ atoms carrying at least $9/10$ of the law. Writing $m_u=|\{g\in\mathcal A:u\in gP\}|$, we have
$$
 \sum_{g,h\in\mathcal A}|gP\cap hP|
 \ge \sum_{u\in B}m_u^2\gg n|\mathcal A|^2.
$$
Every intersection has size at most $n$, giving the assertion. Each quotient has at most $|\mathcal A|$ representations, so $\gg T$ distinct rich quotients occur.

For each rich quotient with two distinct hits $i\mapsto i'$, $j\mapsto j'$, its multiplier is
$$
 \lambda=\frac{z_{i'}-z_{j'}}{z_i-z_j}\in F^\times .
$$
Since $T\to\infty$, a nonidentity quotient exists, giving $c=(z_{i'}-\lambda z_i)/(1-\lambda)\in F$. Also $\bar c\in F$. Fix $g$ for which a positive fraction of $h$ give rich quotients. Replace the family by those $g^{-1}h$. We have (3) with all multipliers in $F^\times$, generating a finitely generated group of rank at most $d$. We can further normalize by a member's inverse to include the identity.

## 3. Removing denominators at all finite places

Write $\lambda_G$ for the multiplier of $G$. For a finite place $v$ of $F$ write $\nu=-\log|\cdot|_v$, extending by $\nu(0)=+\infty$. Suppose a proportion $\alpha>0$ of sites lies in a fixed finite level $E$ of $\nu(z_i-c)$. Then
$$
 s_P(G)\ \ge\ \alpha H(\nu(\lambda_G))-\log 2. \tag{4}
$$
Indeed conditioned on $X\in E$, the value of $\nu(GX-c)$ determines $\nu(\lambda_G)$. Given both this event and the multiplier order, the output is a mixture of uniform laws on sets of size $|E|$, so has entropy at least $\log|E|$. The complementary event, if nonempty, gives entropy at least $\log(n-|E|)$. Concavity gives (4) with the binary entropy loss bounded by $\log 2$. The same estimate holds for a finite level of $\nu(w_i-\bar c)$ because conjugation sends $\lambda_G$ to its inverse.

By Z Theorem 5.1 there is a uniform lower bound for the largest $\alpha$ in the first coordinate. In fact set $r=\min_{i\ne j}\nu(z_i-z_j)$. If one $\nu(z_i-c)<r$ then they are all equal to that value. Otherwise the sites with order strictly above $r$ lie in one class of $\nu(z_i-z_j)>r$, so at least a fixed fraction have order $r$. Thus (3)–(4) imply
$$
 \sup_v H(\nu_v(\lambda_G))=O(1) \tag{5}
$$
over finite places.

On the group generated by these multipliers the valuation homomorphisms span a real vector space of dimension at most $d$, since they vanish on torsion. Select a basis among them. By subadditivity and (5), their joint entropy is bounded, so one joint value occurs on a fixed positive fraction of the rotations. All valuations are constant on this subfamily. Normalize by the inverse of a member. Its multipliers have order zero at every finite place and hence are algebraic units in $F$. Apply the consequence of (3) once more. There is a fixed $\delta>0$ and a set $\Lambda$ of $\gg T$ **distinct unit multipliers** of $\delta$-rich rotations about $c$, since a rotation with given center is determined by its multiplier.

## 4. Bounding the number of rich unit multipliers

For each embedding $\sigma:F\hookrightarrow\mathbb C$ center the two arrays $(\sigma z_i)_i,(\sigma w_i)_i$ at their respective arithmetic means and divide each by its own diameter, writing the result as $U_\sigma=(Z^\sigma,W^\sigma)$. Every entry has modulus at most one. Use these two conclusions of Z Theorem 8.1.

1. For every fixed $\epsilon>0$ the arrays for one realization admit a cover in the maximum norm by at most $C_\epsilon$ balls of radius $\epsilon$, uniformly in the field and the realization along the sequence.
2. In every subsequential weak limit of the empirical measures of sites in $U_\sigma$, as $n\to\infty$ and $\sigma$ varies, all complex affine lines of positive mass are parallel.

Consequently some $b=b(\delta)>0$ works for every sufficiently large $n$ and every $\sigma$ as follows. At least one of $Z^\sigma,W^\sigma$ has diameter at least $b$ on **every** subset of $\ge\delta n$ sites. Otherwise take a sequence where each coordinate has some such subset of diameter tending to zero. The subsets can differ. Take a subsequential weak limit, also taking limits of one representative value in each shrinking set. Each marginal has an atom of mass at least $\delta$ at the corresponding limit by considering closed disks of arbitrarily small positive radius. This gives both a vertical and a horizontal line of positive mass, contradicting conclusion 2.

Fix $\lambda\in\Lambda$ and its matching of at least $\delta n$ sites. Differences of matched coordinates satisfy
$$
 Z^\sigma_{i'}-Z^\sigma_{j'}=\sigma(\lambda)(Z^\sigma_i-Z^\sigma_j),\qquad
 W^\sigma_{i'}-W^\sigma_{j'}=\sigma(\lambda)^{-1}(W^\sigma_i-W^\sigma_j).
$$
Indeed $\bar\lambda=\lambda^{-1}$ in the original realization. These identities hold even when $\sigma$ does not commute with complex conjugation. In the coordinate just selected, the source and image diameters each belong to $[b,1]$. Thus $b\le|\sigma(\lambda)|\le b^{-1}$.

If $\|U_\sigma-U_\tau\|_\infty\le\epsilon$, use the coordinate selected at $\sigma$ and two source sites separated by at least $b$ in that coordinate. Denote their source and image differences by $u_\sigma,v_\sigma$ and the corresponding differences at $\tau$ by $u_\tau,v_\tau$. For a common sign $e\in\{1,-1\}$ we have $v_\sigma=\sigma(\lambda)^e u_\sigma$ and the same equation at $\tau$. Hence
$$
 b\,|\sigma(\lambda)^e-\tau(\lambda)^e|
 \le |v_\sigma-v_\tau|+|\tau(\lambda)^e|\,|u_\sigma-u_\tau|
 \le 2\epsilon(1+b^{-1}).
$$
Even in the inverse case the cost of passing back to the multipliers is at most $b^{-2}$. Choose $\epsilon$ so small that $|\sigma(\lambda)-\tau(\lambda)|\le1/8$ for all $\lambda\in\Lambda$ whenever the arrays are this close.

Use conclusion 1 with radius $\epsilon/2$ and choose an actual embedding from each occupied ball. For the bounded list of representatives, record the cells of the values of $\lambda$ in a fixed finite partition of the disk of radius $b^{-1}$ into cells of diameter at most $1/4$. If two distinct multipliers $\lambda,\mu$ have the same record then
$$
 |\sigma(\lambda-\mu)|\le 1/8+1/4+1/8=1/2
$$
for **every** embedding. The difference is a nonzero algebraic integer, so
$$
 1\le |N_{F/\mathbb Q}(\lambda-\mu)|\le 2^{-[F:\mathbb Q]}<1,
$$
a contradiction. There are therefore only $O_\delta(1)$ multipliers, with the fixed population constants understood. This contradicts $|\Lambda|\gg T\to\infty$ and completes the conditional deduction.

## 5. A direct alternative for the finite places

Here we give a second way to obtain the unit multipliers without applying Z Theorem 5.1. This concerns only §3 above. We still assume Z's complex compactness conclusions in §4. We adapt the last comparison in [Z §5](https://github.com/Puniru01/erdos-1082-note/blob/main/working-paper/large-orders/structure/part2.tex#L127-L132), using the orders about $c$ and A's estimate for binned assignments.

**Claim.** For families as in (3) with algebraic center and multipliers as in §2, every finite place has some value of $\nu(\lambda_G)$ taken on at least a fixed positive fraction of the family, uniformly along the sequence.

If this fails, pass to varying places such that the largest atom of the multiplier order tends to zero. Then $H(\nu(\lambda_G))\to\infty$. By (4) all levels in either of
$$
 U_i=\nu(z_i-c),\qquad V_i=\nu(w_i-\bar c)
$$
have size $o(n)$ uniformly. A possible site at $c$ can be omitted.

There are disjoint sets $X,Y$ of sites, each of size $\gg n$, with $U_x<U_y$ and $V_x>V_y$ for every $x\in X,y\in Y$. To see this, split each list at its median, discarding ties of size $o(n)$. The two opposite off-diagonal cells have equal size up to $o(n)$. Pass to a subsequence of limiting proportions. If the off-diagonal cells have positive proportion, they suffice. Otherwise both diagonal cells have positive proportion. Each pin $i$ in the low-low cell sees $\gg n$ distinct labels into the high-high cell by (1), and all these labels have the same squared-distance order $U_i+V_i$ by strict ultrametric comparison in each coordinate. Since only $O(n)$ labels occur, the low-low cell has only boundedly many values of this sum. Split a positive fraction with constant sum by its median $U$, again removing ties. These two pieces have opposite strict orders as required.

By Cauchy–Schwarz there are $\gg n^3$ comparisons of equal distances $xy,x'y'$ with $x,x'\in X$ and $y,y'\in Y$. Use the unique direct motion $h$ sending $x\mapsto y'$ and $y\mapsto x'$. In the combined list of assignments $X\to Y$ and $Y\to X$, mark each by the $U$-value of its $X$ endpoint minus the $V$-value of its $Y$ endpoint. The two assignments have the same mark since
$$
 U_x+V_y=U_{x'}+V_{y'}
$$
is the equality of orders of the squared distances. Each mark occurs $o(n^2)$ times, by the uniform bound on the $U$-levels.

For a motion $h$ write $k_1,k_2$ for its assignment counts in the respective directions. Those with $k_1=k_2=1$ contribute $o(n^3)$ comparisons by A §2.5, (2.13), with bins given by the marks, $K=2$ and $\theta$ the larger of $n^{-0.02}$ and the largest bin size divided by $n^2$. Indeed [Center.md](Center.md) §4 gives the bound
$$
 O(n^3\sqrt\theta+n^{2.62})
$$
in this use. To check the hypotheses in the realization, $T\ll\sqrt n$ by (2), the circle bound is $O(n^{7/8})$, and (1) gives $O(n)$ comparison partners per assignment. Thus deleting assignments for all motions with at least $n^{0.99}$ hits in $P$ costs $O(n^{2.62})$ comparisons by (2) of Center.md. The remaining line and regulus bounds are exactly as in that section and [SpatialTransfer.md](SpatialTransfer.md) §2.

For any $h$ contributing a comparison, its multiplier $\lambda_h\in F^\times$ satisfies
$$
 \nu(\lambda_h)=U_{x'}-U_x
$$
by the strict order of the first-coordinate gaps. Fixing one assignment $y\mapsto x'$ shows that all its first sources $x$ have the same $U$-value. Likewise all its second images $x'$ have the same $U$-value.

Write $M_X(d)$ for the number of ordered distinct pairs in $X$ with common $U$-value and distance $d$, and $M_Y(d)$ for unrestricted ordered distinct pairs in $Y$ of distance $d$. If $n_j$ are the $U$-level sizes in $X$, the bisector estimate [SpatialTransfer.md](SpatialTransfer.md) (1), (4) gives
$$
 \sum_d M_X(d)^2\le 3n\sum_j n_j^2=o(n^3),\qquad
 \sum_d M_Y(d)^2\le 3n^3.
$$
Since two different assignments in the same direction determine the motion, for $i=1,2$ we obtain
$$
 \sum_{h:k_1 k_2>0} k_i(k_i-1)
 \le\sum_d M_X(d)M_Y(d)=o(n^3).
$$
If $\max(k_1,k_2)\ge2$, then $k_1 k_2\le 2(k_1(k_1-1)+k_2(k_2-1))$. Together with the binned estimate this contradicts the lower bound on comparisons and proves the claim.

Finally normalize to include the identity. If the group generated by the multipliers has a nonzero finite valuation on it, restrict the family to a positive fraction at a common value of that valuation and normalize by one member's inverse. The new group lies in the kernel, so its rank drops by at least one. This preserves the hypotheses of the claim with changed constants. At most $d$ such restrictions give a family of units still satisfying (3). The rich quotient argument and §4 now apply unchanged.
