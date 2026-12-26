# Sublinearly many radii from a suitable center

**Research draft.** This is a proposed transfer of the spatial argument of David Avezzano, [*Distinct distances determined by planar sets in general position*, 20 December 2026](https://hexagonmath.org/pdf/2612.05244v1), denoted **A**. Its validity depends on the written proofs in A, [Motion.md](Motion.md), and the single-circle bound in [RadiusTradeoff.md](RadiusTradeoff.md), including the curve argument in [RichCircle.md](RichCircle.md). The formal verification reported by A does not cover this transfer.

For an $n$-point planar set $P$ with no three collinear let $D(P)$ count positive distances and put
$$
 R(P)=\min_{z\in\mathbb R^2}|\{|x-z|:x\in P\}|.
$$
This counts radius zero if present and allows any center.

**Proposed theorem.** For each fixed $C$, as $n\to\infty$,
$$
 D(P)\le Cn\quad\Longrightarrow\quad R(P)=o(n).
$$
No bound on the number of points on a circle or the multiplicity of a distance at a pin is assumed. The conclusion allows every single circle to contain $o(n)$ sites. It does not by itself establish the half bound in Erdős 1082(i).

Assume for a contradiction that along a growing sequence $D(P)\le Cn$ and $R(P)\ge\alpha n$ for some fixed $\alpha>0$. By [Motion.md](Motion.md), it suffices to produce a fixed positive fraction of the sites which, after similarities and along a subsequence, satisfy A (7.1) in their own size. We adapt A §§2.5–6 to do this. We give the replacements for the uses of the circle condition, retaining the notation and proofs in A at unchanged steps. In particular, we need the written arguments for the normalization in A §§3–4 and the projection and scale estimates of A §§5–6. Applying A's main theorem with the present hypotheses would be unjustified.

## 1. Energy on a target set

For any two subsets $X,Y$ write $a_{pd}(Y)$ for the number of $y\in Y$ at distance $d$ from $p$, including the zero label. Then
$$
 \sum_{p\in X,d} a_{pd}(Y)^2
 \le |X||Y|+2|Y|(|Y|-1). \tag{1}
$$
The diagonal contributes $|X||Y|$. Each ordered pair of different targets has at most two witnesses on its perpendicular bisector. In particular, the number of ordered equal-length comparisons within an $m$-site set, including zero lengths, is at most $3m^3$ by Cauchy–Schwarz over pins.

Retain the sites $p$ with $\sum_d a_{pd}(P)^2\le6n$, at least half the population by (1). Use only this population and its subsets in the spatial argument, passing to subsequences and applying similarities as needed. When a fixed positive fraction is renumbered by its size $n$, every pin in that population satisfies
$$
 \sum_d a_{pd}^2\le K n \tag{2}
$$
for a fixed $K$ depending on the fraction. In applications involving many cells simultaneously we keep (2) at the ambient scale, and apply (1) afresh to each small cell. All estimates also apply to squared-distance labels.

In particular, for any given assignment between sites, there are at most $Kn$ choices of another assignment preserving separation, by Cauchy–Schwarz on the two pinned degree vectors. Reflection of the input or output leaves the estimate unchanged. For a target list of size at least $\beta n$, every such pin sees at least $\beta^2 n/K$ distinct labels to it.

## 2. The motion and line bounds in A §2

Use A (2.7) and (2.8) on the original population as proved under the current assumptions in [Motion.md](Motion.md). These estimates pass to every fixed positive fraction, with the constants changed, since hits and copies only decrease. Similarities conjugate the isometry group. No assertion about $R$ of a subset is needed.

In A §2.5, deleting the lines of assignments of isometries with at least $n^{0.99}$ hits costs $O(n^{1.12})$ lines by (2.7), hence $O(n^{2.12})$ comparisons by (2) above. The argument bounding concurrent and coplanar families is unchanged. For the regulus bound use the conic argument of A with one change. In the circle case apply (1) of [RadiusTradeoff.md](RadiusTradeoff.md) to the original population, with $\varepsilon=1/90$. Every circle contains $O(n^{71/90})$ sites since $R_z\ge\alpha n$ for every center in that population. The bound passes to any fixed positive fraction and to its reflected or rescaled image. This exponent is below $0.99$, so the required $O(\sqrt M)$ bound on a regulus holds whenever $M\ge n^{1.98}$. Thus A (2.11)–(2.13) apply with the original powers and the same cost of deletion.

## 3. Excluding nonatomic mass on a line, A §3

### Pin laws

Let $\Lambda_n$ be the measure with mass $1/n$ per true label including zero. For any bounded test function $\phi$ and the empirical distance law $\nu_{p,n}$ from a pin of the population to a target subset of size at least $\beta n$, (2) gives
$$
 \left|\int\phi\,d\nu_{p,n}\right|
 \le \beta^{-1}\sqrt{K\int |\phi|^2\,d\Lambda_n}. \tag{3}
$$
In bounded charts this passes to weak limits for continuous tests. Equivalently, the limit pin laws have uniformly bounded $L^2$ densities with respect to the limiting label measure, by extension from continuous functions. The same holds when choosing physical pins approaching any support point. In particular $\nu(E)\le K_0\sqrt{\Lambda(E)}$ for Borel sets, with a fixed $K_0$.

In A §§3.1–3.2, after thinning to a horizontal nonatomic limit $\sigma$, lifting the label measure to both signs gives one finite measure with respect to which every $T_{-x}\sigma$, $x\in\operatorname{supp}\sigma$, is absolutely continuous. This is sufficient for A's proof of translation continuity. The translates are a Borel map to the separable space of $L^1$ densities since variation distances are tested on a countable family of continuous functions. The Lusin and translation-invariant metric argument of A §3.2 therefore gives absolute continuity of $\sigma$ with respect to length. Thin and choose the narrowest strip as in A. In the resulting coordinates all ordinates tend uniformly to zero and the limiting horizontal probability has bounded density. As there, $u=y/w$ denotes the scaled ordinate and $A$ the sites with $|u|\le1$.

### A comparison estimate for partitions

Partition sites into disjoint lists $P_i$ of sizes $n_i$. Let $\mathcal E$ be any collection of ordered pairs with the second endpoint restricted, for every first endpoint in $P_i$, to a union $Y_i$ of at most $b$ lists. Suppose each list belongs to at most $b$ such unions. Write $M_d(\mathcal E)$ for the number of its pairs at label $d$. Cauchy–Schwarz over first endpoints, followed by (1), gives
$$
 \begin{aligned}
 \sum_d M_d(\mathcal E)^2
 &\le n\sum_i\big(n_i|Y_i|+2|Y_i|^2\big)
 \le (b+2b^2)n\sum_i n_i^2. \tag{4}
 \end{aligned}
$$
Indeed $\sum_i |Y_i|^2\le b^2\sum_i n_i^2$. The bound is uniform in the number of lists. It also bounds the cross count for two different collections by taking the geometric mean of their respective estimates.

For any fixed small $q>0$, partition by horizontal intervals of width $q$. For large $n$ each list has size $O(qn)$ by bounded limiting horizontal density. The constant is independent of $q$ as $n\to\infty$ first. If physical length belongs to any prescribed interval of width $q$, the absolute horizontal difference belongs to its $o(1)$ enlargement. This gives the bounded numbers of neighboring lists in both directions needed in (4), uniformly over the location of the interval. Therefore the number of matches of two ordered segments at lengths in the interval is $O(qn^3)$. The same estimate holds for matches where the first segment has horizontal gap in absolute value at most $q$, since both physical lengths are then at most $2q$ for large $n$.

### Short matches and graph extraction

This proves the upper bound of A (3.1) and the bounded limiting length density used in its band argument. The lower bound of (3.1) and the proof of A (3.2) use the small-richness estimate A (2.13), the linear label count, the upper bound just proved, and the global $3n^3$ comparison estimate. Hence they apply as written. In particular for each $\eta>0$ and all sufficiently small fixed $q>0$, the number of matches in $A$ of length at most $q$ whose first segment has scaled ordinate gap at most $\eta$ is $\gg qn^3$, with constant independent of $\eta$.

For these first segments use the partition of $A$ into half-open rectangles of side lengths $q,\eta$ in the $(x,u)$ marks. Both endpoints are in the same or neighboring rectangles, so (4) applies with $b=9$. For the second segments use the preceding horizontal bound $O(qn^3)$. Taking the geometric mean yields
$$
 qn^3\ll\big(n\sum_i n_i^2\big)^{1/2}(qn^3)^{1/2},
 \qquad \sum_i n_i^2\gg q n^2.
$$
Every pair in a common rectangle has both coordinate gaps within the prescribed bounds. Passage to the weak limit on that closed condition proves the first estimate of A §3.4 for $\sigma_0\otimes\sigma_0$. The differentiation and disintegration argument there now gives a graph of positive mass.

### The reversing-motion measure

In the construction of $\Theta$ in A §3.4 the bound for its shift marginal follows using at most $Kn$ partners per assignment by (2). For the next step we only need that the source law $\rho$ is absolutely continuous for $\Theta$-almost every parameter. Write $\tau=\int \rho\otimes\rho\,d\Theta$. For every fixed small $q>0$,
$$
 \tau\{|x-x'|<q\}\ll q. \tag{5}
$$
In the approximating finite mixtures, distinct agreements there contribute at most $O(qn^3)$ before normalization by the horizontal comparison estimate. Each pair of distinct agreements determines its reversing motion. Diagonal terms at richness $k>T$ contribute $O(1/T)$ after normalization by $\sum k(k-1)\le3n^3$. At $k\le T$ the number of selected motions is $o_T(n^3)$ by the small-richness estimate of A §3.3 on the selecting matches. Taking weak limits on the open band and then sending $T$ to infinity proves (5).

For half-open dyadic intervals of length $q$, (5) bounds $\int\sum_I\rho(I)^2/q\,d\Theta$ uniformly. The sums are nondecreasing through subdivision, so for almost every parameter the piecewise constant densities are bounded in $L^2$ and have a weakly convergent subsequence. They converge as measures to $\rho$, giving the required absolute continuity. This replaces the stronger joint density estimate in A.

The remainder of A §§3.4–3.5 gives an affine trace. In A §3.6 the source abscissae of two agreements on the trace side differ by $o(1)$ uniformly. The horizontal bound for each fixed $q$, followed by $q\downarrow0$, gives $\sum k(k-1)=o(n^3)$ there. The other side uses the global comparison count, and the low-richness terms are handled by A (2.13). This completes the replacements for A §3.

## 4. Separated scales and rows, A §4

### The tree and label measure

In A §4.1 the smallest disk for nine tenths of any fixed positive population contains a fixed positive fraction of all sites. Each pin sees $\gg n$ distinct labels there by (2), so the separated-radius covering argument is unchanged. At an atomic limit, (3) shows that the mass of every distance from a fixed atom of mass $b>0$ to any point in the support is at least $(b/K_0)^2$ in the limiting label measure. Use that support point as the pin. The distance list from the atom is therefore finite. Two atoms give finite support by intersection of their finite lists of circles. This supplies the branching step of A §4.1.

We use A's tree, simultaneous scales, and distances $F_j$ on prefixes modulo negligible errors. For a fixed finite collection of separated positive roots, construct the label probability $\lambda$ of A §4.2 by assigning mass $1/n$ per physical label between roots to one realizing pair of paths, taking limits and normalizing. Its total mass before normalization is bounded below by (2) applied across two roots. A's second property, the bound on the number of true labels per cylinder, follows by the identical separation argument there.

The first property is replaced by
$$
 \nu_p(E)\le K_1\sqrt{\lambda(E)} \tag{6}
$$
for every source path $p$ in the support, where $\nu_p$ is its row law to the target root. The constant is independent of depth. Indeed for any union $E$ of level-$j$ cylinders choose a physical pin in the specified source prefix. All physical labels to the target prefixes giving those coordinates are among the labels counted for $E$, by separation at fixed depth. The target population has fixed positive proportion. Applying (3) with the indicator of this list of labels and then passing to the limit gives (6). The bound extends by the monotone class theorem from the cylinder algebra. The constants allow the finitely many root pairs. Fixed positive restrictions of a target law and renormalization only multiply the constant by the reciprocal of the retained probability.

The uniform estimate (6) supplies the absolute continuity needed for Lusin's theorem in A §4.2. Keep A's compact restrictions, the comparison of rows in total variation on patches, and the finite-depth physical thinnings. In particular, constants for (6) may depend on the fixed roots and restrictions but are independent of the number of later cells. Restricting the roots as in A §4.4 before building a new system gives the same argument with its own fixed constants.

### Uniformity over all depths

After the restrictions, write $\nu_{p,j}$ and $\lambda_j$ for the laws at depth $j$. For any $U>0$ the event
$$
 E_p(U)=\{s:\nu_{p,j}(s_j)>U\lambda_j(s_j)
                  \text{ for some }j\}
$$
has $\lambda$-measure at most $1/U$. The cylinders at the first violation are disjoint, and summing their $\nu_p$-masses gives at most one. Thus $\nu_p(E_p(U))\le K_1/\sqrt U$. For independent paths $X,Y$ from two roots, condition on $X$ and use $s_j=F_j(X,Y)$. We obtain
$$
 \sup_j \frac{\nu_{X,j}(F_j)}{\lambda_j(F_j)}<\infty
 \quad\text{almost surely}. \tag{7}
$$
Zero denominators occur with probability zero by (6). The same conclusion holds in reverse. For any fixed finite list of ordered pairs the random bound may be taken common to them, and it can be bounded by a fixed constant with arbitrarily high probability. No uniform bound over all source paths and all cylinders is asserted.

For A §4.3 keep its notation for the projected information $b_{i,e}(j)$, length information $L_j$, and count $D_j$. A's supermartingale using the strict convolution estimate (4.3) is unchanged. Its factor $R_j=\lambda_j(F_j)/\nu_{X,j}(F_j)$ now has a positive random lower bound simultaneously at all levels by (7). The maximal inequality still yields A (4.4),
$$
 L_j\ge b_{i,e}(j)+4\gamma D_j-O(1)
$$
with an almost surely finite random error independent of $j$. A (4.5) uses the variation comparison on each patch and needs no pointwise bound on row densities.

In the first paragraph of A §4.4 write $a_i(j)=-\log P_i(X_j)$ for the information in the source prefix under the restricted law. The reverse row at $Y$ gives mass at least $P_i(X_j)$ to $F_j$. Applying (7) in reverse gives $L_j\le a_i(j)+O(1)$ with the same meaning of random error. Thus when projected siblings are eventually distinct, $b_{i,e}(j)=a_i(j)+O(1)$ still forces $D_j$ bounded almost surely. If the source law is nonatomic, each positive patch has infinitely many active levels under that injectivity assumption. Sending deterministic $j$ to infinity in A (4.5) gives the same contradiction. The finite-list consequence of an atom in the remainder of A §4.4 follows from (6) applied to the reverse row on successively longer prefixes, exactly as for the atomic limit above. This justifies the exclusion of atoms and the choice of four transverse roots.

### Comparison estimates and stopping

At any fixed depth, for every merged physical cell of size $m$ the ordered within-cell comparison count is at most $3m^3$ by (1). Each comparison determines the isometry of a specified sign. The thinning in A §4.2 has $m\ll n p_A$ with the same constant at all depths for a cell of mass $p_A$, as it is made at the final level of each fixed truncation. Consequently
$$
 \sum_g k_A(g)(k_A(g)-1)\ll n^3p_A^3
$$
with a uniform constant in A §4.5. After division by $p_A^2$, the sum over cells is $O(n^3)$. This preserves the estimate for two rich cells. For singleton counts use A (2.11) as above. The bound A (4.7) therefore has the same uniformity in the depth. Here as in A the physical population size may be chosen sufficiently large for each fixed depth before using the resulting bound on the path laws.

The stopping argument of A §4.6 only needs the errors in (4.2) and (4.4) bounded by one fixed constant with high probability simultaneously at all levels for the finitely many directions. This follows from the almost sure bounds just proved. The stopping choices, use of (4.5) before comparing the levels and summable contradiction using (4.7) are unaffected. We conclude as in A §4 that after a subsequence and similarities, a positive fraction lies in the unit disk with empirical measures converging to a law giving every line zero mass.

## 5. A covering count for typical sites, A §6.1

Renumber this last population by $n$. Let $\mu_n$ be its empirical probability and $I_j(x)=-\log\mu_n(Q_j(x))$ for dyadic squares of side $2^{-j}$. A fixed pin does not have to see a positive fraction of the sites of *every small square* at different lengths. We replace the count of all occupied squares by a covering count.

Write $N_n(j,s)$ for the least number of level-$j$ squares covering mass at least $s$, and set
$$
 b_n(j)=\log N_n(j,1/2),\quad
 \delta_n(j)=\frac1{2+b_n(j)},\quad
 g_n(j)=\log N_n(j,1-\delta_n(j)).
$$
Both $b_n$ and $g_n$ are nondecreasing in $j$ and $b_n(j)\le g_n(j)\le 2j\log 2+O(1)$. Along any sequence with $j,n\to\infty$, $b_n(j)\to\infty$, since boundedly many shrinking squares carrying half the mass would force an atom in the weak limit by compactness. Thus $\delta=\delta_n(j)\to0$ and $\log(1/\delta)=o(g)$, where $g=g_n(j)$.

For fixed $0<\eta<1/2$, we claim A (6.3) with this choice of $g$,
$$
 \mu_n\{(1/2-\eta)g\le I_j\le(1+\eta)g\}\to1.
 \tag{8}
$$
The upper tail is at most $\delta+e^{-\eta g}$ using the selected cover. If the lower tail has positive mass along a subsequence, choose three sites in heavy squares with triangle area bounded below by a positive constant. This is possible by the line-free limit, since otherwise a positive fraction lies in shrinking neighborhoods of lines. More explicitly, for any fixed positive mass threshold, sufficiently thin strips have less than that mass uniformly in the line for all large $n$, by compactness. Choose two sites separated by a fixed distance and a third a fixed distance from their line.

Let $Y$ be the sites of one of these three squares and put $M=|Y|>n e^{-(1/2-\eta)g}$. By (1), the sum of $\sum_d a_{pd}(Y)^2$ over all pins is at most $3nM$. Except for at most $\delta n/3$ pins this sum at the pin is at most $9M/\delta$. Each such good pin sees at least $\delta M/9$ different squared-distance labels into $Y$, by Cauchy–Schwarz. Thus for at least $(1-\delta)n$ sites all three anchors have this property simultaneously.

Use the measure putting mass $1/n$ on each true squared-distance label including zero. About each of the three squared distances from a good site to the chosen anchors, a window of width $O(2^{-j})$ has mass at least
$$
 (\delta/9)e^{-(1/2-\eta)g}.
$$
Indeed every site of the corresponding heavy square is within $O(2^{-j})$ of its anchor and squared distances are uniformly Lipschitz in this chart. There are therefore only $O(\delta^{-1}e^{(1/2-\eta)g})$ possible mesh intervals for each squared distance, by bounded overlap of their fixed enlargements. For every site at least one pair of its three displacements to the anchors has determinant bounded away from zero by the area identity. For each such pair, two specified mesh intervals restrict the site to $O(1)$ squares, by the projection and perpendicular-coordinate argument of A §6.1. Taking the three possible pairs, we cover mass at least $1-\delta$ by
$$
 O(\delta^{-2} e^{(1-2\eta)g})=o(e^g)
$$
squares, contradicting the definition of $g$. This proves (8).

After (6.3), A §6.1 uses monotonicity, divergence, the upper bound on $g_n(j)$ and (6.3), all retained here. In the case where the lower limiting ratio to $j\log 2$ is zero, choose a fixed $j_0$ for which $N_n(j_0,1/2)\ge2$ eventually, possible by the line-free limit. Thus the minimizing times still tend to infinity. The subsequent information estimates and the selection (6.4) are unchanged. They use actual square masses.

## 6. The close-pair estimate and conclusion

The projection statement of A §5 is independent of the original pin bound. A §6.2 uses the representative probabilities and the bounded total mass of the label measure. In A §6.3 replace the count in one square by the $3m^3$ bound from (1) with $m$ its actual size. The estimate for low richness uses A (2.11) already supplied. No square count from §5 of this note is needed here, since the sizes of the retained squares satisfy (6.4)–(6.5). The intermediate-scale and projection steps in A §§6.4–6.5 apply as written. In A §6.6 the two sums of within-cell comparisons use (1) again, with the same cubic bound on the actual populations of each disk and each polar box. A (2.12) provides the low-richness bound. Therefore A (6.1) holds in this chart.

Use the exponent parameter $1/4$ of A §7.1. Restoring $m$ for the size of the selected positive fraction $Q$, we have
$$
 m^{-2}\#\{(x,y)\in Q^2: |x-y|\le r\}\ll r^{7/4}
 \qquad (m^{-1/1000}\le r\le4).
$$
The implied constant can depend on the chosen sequence. This is exactly the hypothesis of [Motion.md](Motion.md) on a positive fraction of the original population. Its conclusion contradicts $R(P)\ge\alpha |P|$ there, proving the proposed result subject to the stated dependencies.
