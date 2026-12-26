# Spatial estimates used in the superlinear argument

This note checks the transfer needed in [Superlinear.md](Superlinear.md) and gives a way to use it under the qualitative assumption $m=o(n)$ directly. Here $m$ is the maximum number of sites on one circle. In particular the two geometric estimates used below can be obtained without [RichCircle.md](RichCircle.md) or [RadiusTradeoff.md](RadiusTradeoff.md).

Write **A** for David Avezzano, [*Distinct distances determined by planar sets in general position*, v1](https://hexagonmath.org/pdf/2612.05244v1). This is a review of the written argument with changes to the hypotheses. The formal verification discussed in A covers a different statement. The conclusions here remain subject to the proofs in A and the indicated notes.

## 1. What the spatial argument needs to prove

Use a sequence of sets $P$ of size $n\to\infty$ with no three collinear, $D(P)\le Cn$ and
$$
 \sum_d a_{xd}^2\le C_1 n\quad(x\in P),
$$
where $a_{xd}$ counts partners of $x$ at distance $d$, including zero. The preliminary thinning and algebraic realization of Superlinear.md preserve these assumptions with fixed constants and preserve $m=o(n)$ when imposed. Use the entropy parameter $T$ of [Center.md](Center.md). We need two deductions.

* There is no subsequence with $T=O(1)$.
* If $m=o(n)$, the two marked lists of Superlinear.md §3 satisfy its lower bound (4) and the close-pair estimate (5).

Only the first deduction needs moving spatial scales. The second uses the line incidence bound at fixed richness tests. Keeping these two regimes separate permits the following shortcut.

By Center.md §1, for either sign the number of motions with at least $a$ hits is
$$
 O\big(T(n/a)^{12}\big),\qquad 2\le a\le n. \tag{1}
$$
Also $T(Q)\ll_\beta T(P)$ for subsets of size at least $\beta n$. These conclusions use the line cap and linear number of distances. In particular they precede the half-bound hypothesis used to count classes of radii in Center.md §3.

On a circle with $m$ sites, at most $2Cn+1$ angular differences occur, including zero, by the chord formula. They have total multiplicity $m^2$, each at most $m$. Put $a=m^2/(4Cn+2)$. At least $m/2$ differences have multiplicity at least $a$ and give distinct rotations with that many hits. If $a\ge2$, (1) gives
$$
 m\ll T(n/m)^{24}.
$$
The remaining case gives $m\ll\sqrt n$. In particular
$$
 T=O(1)\quad\Longrightarrow\quad m=O(n^{24/25}). \tag{2}
$$
Thus a power bound on circles is available precisely in the part of the proof requiring it.

## 2. Line incidence estimates in both regimes

Write $H$ for a threshold on the number of hits. Delete every assignment belonging to a motion of either sign with at least $H$ hits. One assignment has $O(n)$ comparison partners by Cauchy–Schwarz on the two rows. Formula (1) therefore bounds the cost of deletion by $O(n^2 T(n/H)^{12})$ ordered comparisons.

| Use | $H$ | Minimum line allowance $M$ | Cost in comparisons |
|---|---|---|---|
| Spatial proof with bounded $T$ | $n^{0.99}$ | $n^{1.98}$ | $O(n^{2.12})$ |
| Marked lists with $B=n/m\to\infty$, $T\ll m$ | $nB^{-1/20}$ | $n^2 B^{-1/10}$ | $O(n^3 B^{-2/5})$ |

The estimate $T\ll m$ in the second row follows from Center.md §§1–2. When $T$ is large these sections give $\asymp T$ rotations about one point with bounded entropy increase. If there are $t$ rotations, a noncentral input produces an output atom of mass at most $m/(nt)$, since a preimage is on the same circle and determines its rotation. The central input has probability at most $1/n$. Averaging the excess self-information gives the assertion. Bounded $T$ is immediate.

The assignment lines in A §2.5 are projective. Any concurrent or coplanar family gives pairwise preservation of separation, hence one isometry of some sign by the Gram matrix argument. This explains the deletion in both signs even when counting a specified sign. The bound per regulus from the two rulings in A is $O(m+n^{3/4}+1)$. Indeed a nonzero quadratic obtained from the endpoint projections either contains lines or a circle, or gives $O(n^{3/4})$ possible sites by [Pach–de Zeeuw, Theorem 1.1](https://arxiv.org/pdf/1308.0177). In the first row use (2). In the second use $1\le B\le n$. Both bounds on a regulus are $O(H)$.

After a generic change of chart and padding as in A §2.5, [Guth–Katz, Theorems 2.10–2.11](https://arxiv.org/pdf/1011.4105) apply with $N=\lceil\sqrt M\rceil$. The coplanar bound is at most $N$, the regulus bound is $O(N)$ and actual concurrency is at most $N$. This gives A (2.11) through all actual richness values. In particular for bins of at most $\theta n^2$ assignments, $\theta n^2\ge H^2$, the cost of comparisons in one bin at a motion with at most $K$ assignments from that bin, summed over all bins, is
$$
 O(n^3\sqrt\theta\log(2K))+\text{cost of deletion}. \tag{3}
$$
Group whole bins as in A (2.13). At a point incident to $j$ lines of a group the contribution is at most $\min(j^2,Kj)$, even if another bin is rich. This bound also works when the test on a bin counts all its original assignments before deletion.

## 3. Where a pointwise pin bound might have entered

For the remainder of the spatial proof suppose $T=O(1)$. The needed replacements are in [SpatialTransfer.md](SpatialTransfer.md), §§1 and 3–6, abbreviated **S**. Section 2 above supplies the incidence hypotheses. Here is the dependency check at the limiting steps.

**The horizontal limit, A §3.** The pin law in S (3) is absolutely continuous against one finite label measure. Lifting the two signs on a line gives a common measure for all translates from the support, sufficient for Lusin's theorem in A §3.2. After thinning to bounded horizontal density, S (4) gives $O(qn^3)$ comparisons in a length interval of width $q$ for each fixed small $q$, uniformly in the interval. This supplies both the upper bound in A (3.1) and a bounded limiting length density for A (3.2). The short-segment lower bound and the band exclusion count internal pairs of agreements at a motion. They use (3) above with fixed mesh first, then send that mesh to zero. The graph extraction uses the geometric mean of the two restricted comparison bounds in S §3.

The two marginals in A §3.4 require different arguments. The shift marginal uses $O(n)$ partners per assignment. For the conditional source law $\rho$, it suffices to bound the mixture of $\rho\otimes\rho$ on $|x-x'|<q$ by $O(q)$ as in S (5). At dyadic width $q$ this bounds the mean of $\sum_I\rho(I)^2/q$, increasing through refinements. Hence almost every source law has an $L^2$ density, which suffices for the positive-length conclusion in A (3.4). The final strip contradiction uses the same short-gap estimate with $q$ fixed before passage to the limit.

**Row laws at all depths, A §4.** The square-root bound S (6) suffices for finite support at an atomic split. A path atom of mass $p>0$ likewise gives a lower bound $(p/K_1)^2$ for the mass under $\lambda$ of each possible distance sequence from that atom, using the reverse row. The fixed positive restrictions in A §4.4 only change the constants. The absolute continuity in S (6) allows the compact restrictions of A §4.2. The activity estimate A (4.5) uses variation distance on patches.

The likelihood ratio in A §4.3 needs control simultaneously in the depth $j$. For fixed $p$, the cylinders at the first violation of $\nu_{p,j}>U\lambda_j$ are disjoint. Their union has $\lambda$-mass at most $1/U$ and row mass at most $K_1/\sqrt U$. Thus for almost every sampled pair, uniformly in $j$, the factor $R_j$ of A is bounded below by a positive random constant. This is enough for A (4.4). The reverse ratio gives the upper bound on length information in A §4.4. For the finitely many ordered root pairs, the random errors can be bounded by one deterministic constant on an event of arbitrarily high probability. One applies A (4.5) at each source's own stopping choice before choosing the global earliest crossing, as required for independence of the target.

**The weighted comparison bound, A §4.5.** For merged cells of masses $p_A$ the within-cell comparison bound is $O(n^3p_A^3)$ by S (1) on the actual cell. The constants in the physical thinning are uniform in the truncation depth. Dividing by $p_A^2$ and summing costs $O(n^3)$. For singleton agreements at masses $p\asymp2^{-k}$ and $q\asymp2^{-l}$ the smaller line allowance is of order $n^2\min(p,q)$. At fixed depth it exceeds $n^{1.98}$ eventually. The estimate from A (2.11) is $O(n^3pq(1+k+l)/\sqrt{\min(p,q)})$. The second threshold in A (4.7) cancels the square root and leaves a summable $(1+k+l)^{-3}$. Deletion is negligible for every fixed nonempty product of cells before taking the limit. Hence no lower bound uniform in depth on individual cell masses is needed.

## 4. Moving scales and the triangle count

In A §6.1 use $g_n(j)$ from S §5, the logarithm of a covering number for mass $1-\delta_n(j)$. For a heavy square of size $M_0$, S (1) bounds the total of pinned row squares into it by $3nM_0$. Markov at $9M_0/\delta_n(j)$ allows three such squares as anchors with at most $\delta_n(j)n$ bad pins in total. Thus the two-coordinate inverse count covers at least the required mass. Since $\log(1/\delta_n(j))=o(g_n(j))$, the loss in S (8) is absorbed. The later selection A (6.4) requires monotonicity and divergence of $g_n$, its upper bound $2j\log 2+O(1)$ and A (6.3). The modified function has all these properties. A §5 and the projection estimates A §§6.2, 6.4–6.5 use the selected square probabilities and the total label measure.

Two estimates involve simultaneous comparisons at moving resolutions. The first row of the table is sufficient for both.

* In A §6.3, $M$ now denotes the scale variable of A (6.4), at most $O(n^{0.002})$. The line allowance of order $n^2 M^{-1+\eta}$ is $\gg n^{1.998}$. A (6.9) is $\gg n^{2.997}$. For the rich motions the sum of cubed square sizes costs $O(n^3\sum_x\pi_x^3)$ by S (1), giving the same $O(n^3 M^{-3/2+10\eta})$ bound after multiplication by the square count $K$.
* In A §6.6, let $\Delta$ denote the exponent loss called $D$ there, $\eta=\Delta/10000$, $\tau=100\eta$ and $e=\eta/2$. The lower bounds $a\alpha\ge\delta^{2-\Delta+2\tau+\eta}$ and $\beta\gg\delta^{2-\tau+\eta}$ make both line allowances $\gg n^{1.998}$ since $\delta\ge n^{-1/1000}$. A (6.19) is $\gg n^3\delta^4\ge n^{2.996}$. The ratio for low richness is $O(\delta^{47.5\eta}\log(1/\delta))$. For high richness the disk and box sums use S (1) with the actual populations, giving ratio $O(\delta^{\Delta/4-\tau/2-9\eta/4-e/2})$. Both tend to zero.

Thus the transfer through A (6.1) gives the chart in Center.md (7) with $s=7/4$. On the resulting positive population of size $n'$ the parameter $T$ of that population stays bounded by Center.md (3). Center.md §§5–7 now give a contradiction. Equivalently one can keep A's original final scales and use [Motion.md](Motion.md) §3 from its application of A §7.2 onward, since bounded $T$ supplies the entropy estimate there. The triangle count at the first edge uses at most $3(n')^3$ equal-segment comparisons in total by S (1). The circle incidence bound for the fourth site uses the line cap on the centers. This proves the first deduction of §1.

## 5. Marked lists with arbitrarily slow decay of $m/n$

Now let $B=n/m\to\infty$, with no bound on $T$ beyond $T\ll m$. Only the second row of the table is needed. For two disjoint assignment lists as in Superlinear.md §3, let $k_1,k_2$ denote the two counts at a motion of one fixed sign. Assume $\gg n^3$ comparisons between the lists.

For approximate marks with errors at most $\epsilon_n=o(1)$ use a translated grid of width $w_n\to0$ with $\epsilon_n/w_n\to0$. The expected number of comparisons cut by the grid is $O((\epsilon_n/w_n)n^3)$ in fixed dimension. For exact marks just take fibers. In both cases take $\theta$ to be the maximum of $B^{-1/10}$ and the largest bin size divided by $n^2$. Then $\theta=o(1)$ by the occupancy assumption. At a motion with $k_1,k_2\le K$ the count in a common bin is at most $2K$ assignments. Formula (3) at $2K$ bounds the number of these comparisons by $o_K(n^3)$ for each fixed $K$.

Since $\sum_{k_i\ge2} k_i^2\le6n^3$ for each list, comparisons with $k_1=1$ and $k_2>K$ cost $O(n^3/K)$. On taking $K$ sufficiently large and discarding both exceptional classes we retain $\gg n^3$ comparisons with $k_1\ge2$. Write
$$
 U=\sum_{k_1k_2>0} k_1(k_1-1).
$$
Those with $k_2=1$ cost at most $U$, and those with $k_2\ge2$ cost at most $\sqrt{12n^3 U}$ by Cauchy–Schwarz. This forces $U\gg n^3$. For the contradictory upper bound in a close-source application, S (4) uses exact fibers or a grid with boundedly many neighboring cells in each direction. The sum of squared occupancies is $o(n^2)$, giving squared distance-count sum $o(n^3)$. Pairing with unrestricted images by Cauchy–Schwarz gives $U=o(n^3)$, and interchanging sources with images works as well.

This proves the second deduction. Even if $B$ grows more slowly than any positive power of $\log n$, the factor $\log(2K)$ in (3) is harmless because $K$ is fixed before taking $n\to\infty$.
