# A common center and many rotations

**Research draft.** This proposed necessary condition for a growing sequence of counterexamples to Erdős 1082(i) depends on the written argument of David Avezzano, [*Distinct distances determined by planar sets in general position*, 20 December 2026](https://hexagonmath.org/pdf/2612.05244v1), denoted **A**, and the transfers in [Motion.md](Motion.md) and [SpatialTransfer.md](SpatialTransfer.md). We also use [RichCircle.md](RichCircle.md) and the bounded-rank unit equation argument of [Inverse.md](Inverse.md). This draft has no independent formal verification. The conclusions concern hypothetical counterexamples and do not establish their nonexistence.

Throughout, $P$ is a planar set of $n$ points with no three collinear, and
$$
 k=D(P)<\lfloor n/2\rfloor.
$$
Only large $n$ matter. Put $k_P(g)=|P\cap gP|$ for a Euclidean isometry $g$. For $X$ uniform on $P$ and $G$ independently uniform on any nonempty set of at most $n^2$ direct isometries put
$$
 s_P(G)=H(GX)-\log n,\qquad
 T(P)=\exp\sup_G\big(H(G)-4s_P(G)\big).
$$
Entropy is in nats. Thus $1\le T=T(P)\le n^2$. Use the same definition in the size of any other population.

## Proposed conclusions

Along any growing sequence of such sets,
$$
 (\log n)^{1/4-o(1)}\le T\ll \sqrt n . \tag{1}
$$
There is a point $c=c(P)$ with the following properties.

* For every fixed $\delta>0$ and all sufficiently large $n$, every isometry $g$ with $k_P(g)\ge\delta n$ fixes $c$, including orientation-reversing isometries. For some absolute $\delta_0>0$, at least a constant times $T$ rotations about $c$ have $k_P(g)\ge\delta_0 n$. Thus the common center is unique.
* There is a set $\mathcal S$ of $O(T)$ rotations about $c$ in a subgroup of absolute bounded rank. For each fixed $\epsilon>0$, all but at most $\epsilon n$ sites $x$ satisfy $|\{g\in\mathcal S:gx\in P\}|\gg_\epsilon T$. Both the set and the subgroup can be chosen independently of $\epsilon$. In particular, apart from those exceptional sites, $O_\epsilon(n/T)$ circles about $c$ suffice to cover $P$. Even including all sites, the number of distinct radii about $c$ is $O(n/\log(2T))$.
* For families of direct isometries whose images of $c$ are pairwise distinct, the bound $H(G)\le4s_P(G)+O(1)$ holds. For every $Q\subseteq P$ of size at least $\beta n$ with fixed $\beta>0$, $T(Q)\asymp_\beta T(P)$.

The subgroup of rotations is identified with a subgroup of the complex unit circle. Rank means torsion-free rank. In particular, the argument allows infinite-order rotations.

## 1. The entropy parameter and relative motions

We first collect consequences that do not require a center. They apply with changed constants to sets without collinear triples having at most a fixed multiple of their size in distances.

**Near the supremum.** Choose $G$ within one of the defining supremum for $\log T$. A §2.2, as explained in [Motion.md](Motion.md), gives $s_P(G)=O(1)$. For clarity, with $Y$ an independent copy of $X$ independent of $G$, the bound used there is
$$
 H(GX,GY)-2\log n\le \tfrac53s_P(G)+O(\log(2+s_P(G))).
$$
The marginal atoms have mass at most $1/n$, every line has mass at most $2/n$, and the pairs have distance in the label list including zero. These are the inputs to the incidence estimate A (2.1) on the dyadic probability classes in that proof. Given $GX=u$ the posterior $G_u$ is uniform on the maps whose images contain $u$. Its expected entropy is $H(G)-s_P(G)$, and $\mathbb E s_P(G_u)$ is at most $\tfrac23s_P(G)+O(\log(2+s_P(G)))$. Comparing with the supremum gives the claimed bounded increase. This reasoning applies to a supremum over any class closed under passing to nonempty subfamilies.

Thus the family has size $\asymp T$. As in A, take a set $D$ of at most $Kn$ atoms of the law of $GX$, each of mass at least $1/(Kn)$, carrying at least $0.99$ of the probability. Such a fixed $K$ follows by Markov's inequality on the excess self-information. Each line contains at most $2K$ members of $D$. Keep a subset $\mathcal A$ of at least nine tenths of the motions with $|gP\cap D|\ge0.9n$. By Cauchy–Schwarz on $D$, at least a fixed positive fraction of ordered pairs $g,h\in\mathcal A$ have $|gP\cap hP|\ge\delta n$ for a fixed $\delta>0$. Each relative motion $g^{-1}h$ has at most $|\mathcal A|$ representations, so there are $\gg T$ different direct motions with at least $\delta n$ hits.

**Counting rich motions.** In either orientation,
$$
 \#\{g:k_P(g)\ge a\}\ll T(n/a)^{12}\qquad(2\le a\le n). \tag{2}
$$
Indeed, the elementary estimate $3n^3/(a(a-1))$ follows from the bisector count in [Motion.md](Motion.md), §1. If this estimate exceeds $n^2$, it is already $O((n/a)^4)$. Otherwise use the uniform law of that family and the fact that its union of images has size $O(n(n/a)^3)$ by A (2.3) for $a$ above a fixed constant. Bounded $a$ are immediate. For reversing maps, reflect the input first. $T$ is unchanged by any similarity, including reflection, by conjugation of the admissible families. Together with the preceding lower count, (2) implies
$$
 T(Q)\ll_\beta T(P) \qquad (Q\subseteq P,\ |Q|\ge\beta n). \tag{3}
$$
Indeed the $\gg_\beta T(Q)$ motions with a fixed positive proportion of hits in $Q$ have $\gg_\beta n$ hits in $P$.

## 2. Concentration in one rotation class

This section assumes $T$ exceeds a sufficiently large absolute constant. No lower bound on the number of radii is imposed. For the supremum restricted to translations, A §§2.2–2.3 prove an absolute bound on the entropy deficit, using only the line cap, the linear distance bound, and absence of three-term progressions, as in [Motion.md](Motion.md). This gives $O(1)$ translations mapping at least $0.9n$ sites into the target $D$ with its fixed line cap, also for any rotated input, by A (2.3). Indeed the elementary bound $|D|/0.9$ on their number makes them eligible for the entropy inequality. Hence every class in $\mathcal A$ with a specified rotation part has bounded size.

For use below, here are the product-set details of A §2.3. Write $M=|\mathcal A|\asymp T$. The set $\mathcal R$ of direct motions with at least $\delta n$ hits has $O(M)$ elements by (2). Join two copies of $\mathcal A^{-1}$ when $xy^{-1}\in\mathcal R$. The graph has positive density, say $\rho$. Call two left vertices bad partners if they have fewer than $\rho^2 M/64$ common neighbors. For the neighborhood $W$ of a uniform right vertex the expected $|W|^2$ is at least $\rho^2 M^2$ and the expected number of ordered bad pairs in it is at most $\rho^2M^2/64$. Choose $W$ with $|W|^2-32\#\mathrm{bad}\ge\rho^2 M^2/2$. Removing vertices with more than $|W|/4$ bad partners in $W$ leaves $\mathcal B$ of size $b\gg M$. Every $x,y\in\mathcal B$ have $\gg M$ common good partners $z\in W$. For each choose common neighbors $p$ of $x,z$ and $q$ of $z,y$. There are $\gg M^3$ distinct tuples
$$
 (xp^{-1},zp^{-1},zq^{-1},yq^{-1})\in\mathcal R^4
$$
for fixed $x,y$, since the tuple recovers $p,z,q$ given $x$. Its alternating product is $xy^{-1}$. Counting tuples yields $|\mathcal B\mathcal B^{-1}|=K_1 b$ with $K_1=O(1)$.

Take $E$ to be the elements of $\mathcal B^{-1}\mathcal B$ with at least $b/(2K_1)$ representations. The sum of squared multiplicities equals that of $\mathcal B\mathcal B^{-1}$ by rearranging the product equality. It is at least $b^3/K_1$, and the unpopular products account for at most half this lower bound. Thus $E$ is symmetric and $|E|\asymp b$. Also $|E^4|=O(b)$ where here $E^4$ denotes the fourfold product set. Choose one factorization per product and represent each factor as $v_i^{-1}w_i$ from $\mathcal B$. The five entries
$$
 (v_1,w_1v_2^{-1},w_2v_3^{-1},w_3v_4^{-1},w_4)
$$
recover the product, its assigned factorization and then all $v_i,w_i$. There are at most $b^2(K_1 b)^3$ tuples and at least $(b/(2K_1))^4$ per product. Finally, each rotation part occurs $O(1)$ times in $E$ by counting pairs $v^{-1}w$ with that part, using the rotation-part bound on $\mathcal B$ and dividing by the representation threshold.

Let $e\in E$ be a nontranslation, with fixed point $d$. The conjugates $u e u^{-1}$ for $u\in E$ have one rotation part and $|Ed|$ distinct centers. Multiply on the right by one element of $E$ per rotation part. Distinct rotation parts distinguish these multipliers and right cancellation distinguishes the conjugates. Hence
$$
 |Ed|\cdot\Omega(b)\le |E^4|=O(b).
$$
If two different centers $d,d'$ arose, every direct isometry of $E$ would be determined by a pair in $Ed\times Ed'$, impossible for large $b$. Thus all nontranslations in $E$ fix the same point $d$, and only $O(1)$ elements are translations.

There are now $\gg T^2$ pairs $g,h\in\mathcal B^{-1}\subseteq\mathcal A$ with $gh^{-1}$ fixing $d$, or equivalently $g^{-1}d=h^{-1}d$. Some class of $\gg T$ maps therefore sends a common point $c$ to $d$. Compose them on the left by the inverse of one of them. We obtain a set $A$ of rotations about $c$ with
$$
 |A|\asymp T,\qquad |A^{-1}A|\le|\mathcal B\mathcal B^{-1}|=O(T).
 \tag{4}
$$
Here $A$ without section or equation numbers denotes a set of rotations. For every subset $A'$ of a fixed positive fraction of $A$, uniformly sampled as $G'$, one has $s_P(G')=O(1)$ with constants allowed to depend on that fraction. Undo the normalization and condition the original $G$ on this subfamily. Entropy is concave and the increase on the complement is nonnegative. The conditional increase is at most the original increase divided by the retained proportion.

## 3. A fixed subgroup and the square-root upper bound

The lift and rank argument of [Inverse.md](Inverse.md) gives a subset $A'\subseteq A$ of size $\asymp T$ contained in one coset of a subgroup $\Gamma\le S^1$ of rank $O(1)$. For details, a bounded difference ratio in (4) implies a bounded sum ratio by the abelian sum-difference inequality. Lift the angles to $[0,2\pi)$, at most doubling the sumset size. Their finitely generated torsion-free group is isomorphic to some $\mathbb Z^D$. Apply [Gowers–Green–Manners–Tao, Theorem 1.3](https://arxiv.org/pdf/2311.05762) as in that note and map the low-rank differences back to the circle.

Use $\mathcal S=(A')^{-1}A'$, a set of $O(T)$ rotations in $\Gamma$. Write $t=|A'|$ and $k_x=|\{g\in\mathcal S:gx\in P\}|$. For $x\ne c$ and $g\in A'$, the atom probability at $gx$ for $G'X$ is at most $k_x/(nt)$. In fact any preimage site is of the form $h^{-1}gx$ and determines the rotation $h$ uniquely. All atoms have mass at most $1/n$. The entropy bound at the end of §2 gives
$$
 \sum_{x\in P\setminus\{c\}}\log^+(t/k_x)\le O(n). \tag{5}
$$
This proves the asserted return estimate by Markov. Each such return of $x\ne c$ gives a different point in a single $\Gamma$-coset on the circle through $x$ about $c$. This proves the covering statement after discarding the exceptional sites. For the bound on the full number of radii use the threshold $\sqrt t$ in (5), counting at most $O(n/\log(2t))$ exceptional sites and $O(n/\sqrt t)$ other radii.

We include the argument giving the upper bound on $T$ so that only the finite-rank list intersection estimate is needed from [Inverse.md](Inverse.md). At each positive radius partition the directions into $\Gamma$-cosets. Write $B$ for the total number of classes and $M_*$ for the largest class size. By (5), $M_*\gg T$. A list of distinct ratios in one coset from a given pair of radii gives squared lengths by the cosine rule. Lists from two distinct unordered pairs of radii have $O(1)$ ordered coincidences by the unit equation estimate in the last section of [Inverse.md](Inverse.md), since the rank is bounded. For weighted lists with total weight $L_*$ suppose each length has weighted multiplicity at most two at each unordered pair of radii. Write $S_*$ for the total weighted number of entries, omitting zero distances. Then by Cauchy–Schwarz
$$
 S_*^2\le k(2S_*+O(L_*^2)). \tag{6}
$$

There are $R\ge2$ positive radii, since one circle with a possible center gives the half bound as in [Regular.md](Regular.md), §2. Take a pin at each radius and direct it to every class, with weight one on its own radius and half on other radii. The multiplicity condition follows since a pin sees at most two targets at a given distance on any one of these circles. Here $q=(R+1)/2$, $L_*\le qB$ and $S_*=q|P\setminus\{c\}|-R\ge q(n-3)$. As $q\ge3/2$ and $k\le n/2$, (6) gives $B\gg\sqrt n$. Now take $\ell=\min(B,\lceil\sqrt n\rceil)$ pins from different classes and direct them to the largest class, with weight one. At the same radius the pins belong to different cosets, so the lists of ratios are disjoint, and at most two ratios give the same length. With $L_*\le\ell$ and $S_*\ge\ell M_*-1$, (6) gives $M_*=O(\sqrt n)$. This proves $T\ll\sqrt n$, including the case of bounded $T$.

For the reverse comparison to (3), a near-maximizer on $P$ now has size $O(\sqrt n)$ and is eligible on every $Q$ of size $m\ge\beta n$ for large $n$. By conditioning on whether $X\in Q$,
$$
 s_P(G)\ge (m/n)s_Q(G)-\log 2.
$$
The loss allows for the binary entropy of the partition. Thus $s_Q(G)=O_\beta(1)$, proving $T(Q)\gg_\beta T(P)$.

## 4. Recovering the spatial chart

We need a version of [SpatialTransfer.md](SpatialTransfer.md) before its final use of [Motion.md](Motion.md). Fix $3/2<s<2$. After a subsequence some $Q\subseteq P$ of size $m\gg n$ admits similarities into the unit disk with
$$
 m^{-2}\#\{(x,y)\in Q^2:|x-y|\le r\}\ll r^s
 \quad (m^{-1/1000}\le r\le4). \tag{7}
$$
Here and below the constants may depend on the sequence and $s$.

We justify the two changes in the spatial proof. For the regulus argument replace the circle bound from $R(P)\ge\alpha n$ by the bound $O(n^{6/7+\eta})$ for any fixed $\eta>0$ from [RichCircle.md](RichCircle.md) in the original counterexample. Use, for example, $\eta=1/100$. The same bound holds with changed constants on all fixed positive fractions in their own size, and the exponent is less than $0.99$.

Next, A (2.7) acquires the factor $T$ of (2), which is $O(\sqrt n)$ in any population of fixed positive proportion by (3). Thus in A §2.5 the number of motions of either sign with at least $n^{0.99}$ hits is $O(n^{0.62})$. As in [SpatialTransfer.md](SpatialTransfer.md), §1, use the population trimmed to bounded squared degree sums, giving $O(n)$ comparison partners per assignment. Deleting all assignments for those motions costs $O(n^{1.62})$ lines and $O(n^{2.62})$ comparisons, using $n$ here for the size of the current fixed positive fraction. The surviving lines satisfy the same point, plane and regulus conditions. The bounds for survivors in A (2.11)–(2.12) are unchanged. For bins in A (2.13) replace the additive deletion cost by $O(n^{2.62})$.

These estimates suffice everywhere before A §7. Specifically, A §3 takes limits after division by $n^3$ at fixed meshes. A §4.5 first fixes each truncation depth, so its finitely many nonempty products have lower bounds by positive depth-dependent constants times $n^3$. A §6.3 has lower bound $\gg n^3 M^{-3/2+24\eta}$ in its notation with $M=O(n^{0.002})$, and A §6.6 has lower bound $\gg n^3\delta^4$ with $\delta\ge n^{-1/1000}$. All dominate the new deletion cost. The global repeated-triangle estimate A (2.8) is not needed in these steps. The pin-law, partition, path and covering estimates of [SpatialTransfer.md](SpatialTransfer.md) are unaltered. Thus the argument there through A (6.1) gives (7), choosing A's exponent parameter $2-s$.

## 5. Typical triangles with a variable entropy bound

For the remainder of the counting argument use the normalized population $Q$ of size $m$ in (7). Write $L=\log(2m)$, $\mathcal D$ for its positive distances, $k(g)=|Q\cap gQ|$ and
$$
 d(U)=|\{y\in Q: |U-y|\in\mathcal D\cup\{0\}\}|
$$
for any plane location $U$. We use $T=T(P)$ throughout. For an ordered triple $t$ of distinct sites let $m(t)$ count ordered copies with the same three lengths. For $0<\theta\le1$ let $m_\theta(t)$ count isometries of either sign taking $t$ into $Q$ with $k(g)\ge\theta m$. Since triples are noncollinear, copies correspond bijectively to isometries.

We claim that for every fixed $\eta>0$, outside at most $\eta m^3$ triples,
$$
 m(t)\ll_\eta F L,\qquad F=T(1+\log T)^4. \tag{8}
$$
By the argument of A §7.2,
$$
 \sum_t m_\theta(t)^{1/4}\ll T^{1/4}m^3(1+\log(1/\theta)). \tag{9}
$$
Indeed take inverses of the counted maps of the more numerous sign at each $t$. Their number is at most $m(m-1)$ by the image of the first edge, so the definition of $T(Q)$ and (3) show their images of $Q$ have union of size $\gg m(m_\theta(t)/T)^{1/4}$. For reversing maps reflect the input. Each $U$ in the union sees all three sites at allowed distances and has $d(U)\ge\theta m$. The count in A (2.4), justified by the line cap in [Motion.md](Motion.md), gives
$$
 \#\{U:d(U)\ge j\}\ll m^4/j^3\quad(3\le j\le m).
$$
Summing $d(U)^3$ for $d(U)\ge\max(3,\theta m)$ yields (9).

Take $J=\lceil\log_2(A_0 F)\rceil$ with $A_0$ sufficiently large in terms of $\eta$ and the fixed constants. By subadditivity of the fourth root and (9),
$$
 m^{-3}\sum_t\left(\sum_{j\ge J}2^{-j}m_{2^{-j-1}}(t)\right)^{1/4}
 \ll T^{1/4}(J+2)2^{-J/4}
 \ll (1+\log A_0)A_0^{-1/4}.
$$
Thus except for at most $\eta m^3/2$ triples the inner sum is at most $1/4$. Call the other triples good. For good $t$, isometries taking it into $Q$ with $k(g)\le 2^{-J}m$ account for at most $m/4$ matched fourth sites by summation over dyadic ranges. Hence at least $m/2$ choices of $w$ outside $t$ have the property that every embedding of $(t,w)$ into $Q$ has $k(g)>2^{-J}m$. The total number of such embeddings is at most
$$
 m_{2^{-J}}(t)\le m_{2^{-J-1}}(t)\le 2^J/4\ll_\eta F.
$$
For each such $w$ and every $g$ taking $t$ into $Q$, record $(gt,gw)$ even if $gw$ is outside $Q$. The number of different records is at most $\sum_{d(U)\ge3} d(U)^3\ll m^4 L$. Each record has multiplicity $O_\eta(F)$, since fixing one preimage, every other arises from an embedding of that preimage quadruple into $Q$. This gives $\sum_{t\ {\rm good}}m(t)\ll_\eta m^3 F L$, proving (8) by Markov's inequality.

## 6. Near-collinear comparisons

We describe the choices of scales in A §§7.3–7.5 in detail because they affect the growth rate in (1). Use A (7.4) and (7.6) on $Q$ with the exponent $s$ from (7). The Fourier sum proving the interval bound converges for $s>3/2$. The strip-weight bound uses $s>1$. In particular, for independent uniform sites $x,y$, any fixed $A_1>0$ and $\ell\ge m^{-1/1000}$,
$$
 \mathbb E\#(\mathcal D\cap[|x-y|-A_1\ell,|x-y|+A_1\ell])\ll_{A_1} m\ell. \tag{10}
$$
For each width $h=4^{-j}$ with $m^{-1/2500}\le h\le m^{-1/5000}$, A (7.6) gives symmetric weights on ordered triangles bounded by a constant, of total $\gg hm^3$, and sum over the third site $O(hm)$ for any fixed first pair. On the support, all sides have length at least a fixed $b>0$, the third vertex is within $O_b(h)$ of the line through the first pair, and one length equals the sum of the others to within $12h^2/b$.

Use a threshold $K=\kappa L$ for a sufficiently small fixed $\kappa>0$. For dyadic integers $D$ with $K/2\le D\le m$ put
$$
 R_D=\max(D^{-3/4},m^{-1/5000}),\qquad \xi=(2-s)/4>0 .
$$
A positive label $r$ is regular when at every such $D$,
$$
 \#(\mathcal D\cap[r-3R_D,r+3R_D])\le m R_D^{1-\xi}. \tag{11}
$$
The fraction of ordered pairs with nonregular labels is $O(\sum_D R_D^\xi)=o(1)$ by (10), since this sum is $O(K^{-3\xi/4}+L m^{-\xi/5000})$.

As in A §7.4, impose its (7.8) at the first edge of each triangle $(a,b',z)$, requiring at most $C_4 mh^2$ labels within $200h^2/b$ of that length. This costs an $O_b(1/C_4)$ fraction of all first pairs by (10). There are then $O(h^2m^3)$ possible ordered length triples, since the first length lies within $12h^2/b$ of the sum or absolute difference of the other two. Also require at least $m/2$ fourth sites $w$ distinct from the triple with all three incident lengths regular and
$$
 m(a,b',w)\le C_\eta F L. \tag{12}
$$
Indeed the sites with more than $m/10$ nonregular partners number $o(m)$, and by (8) the first pairs with more than $m/10$ exceptions to (12) number at most $10\eta m^2$. Removing all these failures costs $O((o(1)+\eta+1/C_4)hm^3)$ in weight by the pair bound. Thus at least $c_1 h m^3$ eligible triangles remain at each width for $\eta$ small and $C_4$ large.

Take widths in increasing order and choose $\lfloor c_1 h m^3/2\rfloor$ eligible triples at each, without reusing a triple. Earlier widths sum to at most $h/3$. Partition them by ordered length type and orientation and then into blocks of size $\lfloor c_2/h\rfloor$, discarding incomplete blocks. For a small fixed $c_2>0$ the incomplete blocks cost only a small fraction, by the length triple bound. Thus ordered pairs of different triples within a block give $\gg m^3 L$ comparisons in total, with no repeated ordered pair. Each fixes a direct isometry. Comparisons with $k(g)<K$ number at most $3m^3 K$ by the first-edge count and the number of matched third sites. Taking $\kappa$ sufficiently small leaves $\gg m^3L$ comparisons with $k(g)\ge K$. This choice is consistent because the regularity exceptions are $o(1)$ for every fixed positive $\kappa$, and the other constants in the lower count can be taken independent of $\kappa$.

For each retained comparison $(a,b',z)\mapsto(x,y,z')$ and each admissible fourth site, record $(U,x,y,z')$ with $U=gw$. These records number $\gg m^4 L$ with multiplicity. A record has at most $C_\eta FL$ preimages by (12). Once a single preimage exists, the type of $(x,y,U)$ has at most this many copies in $Q$. Each determines the direct motion and then $z$. No ordered triangle pair was used twice. Thus there are
$$
 \gg m^4/F\qquad\text{distinct records}. \tag{13}
$$

## 7. Counting records with their actual richness

As in A §7.5, each $U$ has $d(U)\ge K$ since $gw=U$ and $w$ is a site. The distances from $U$ to $x,y,z'$ are regular. Fix a dyadic range $D\le d(U)<2D$ and abbreviate $R=R_D$. The location count used for (9) gives
$$
 \sum_U d(U)^j\ll m^4 D^{j-3}\qquad(j=1,2,3). \tag{14}
$$
Partition the unit disk into half-open squares of side $R$. For each such square $B$, set $a_B=|Q\cap B|$ and let $d_B(U)$ count its sites at regular distances from $U$.

For an absolute sufficiently large $j_0$, the higher degrees satisfy
$$
 \sum_U\sum_{B:\ d_B(U)>j_0} d_B(U)^3
 \ll m^2 R^{1-\xi}\log(2D)\sum_B a_B^2 + m\sum_B a_B^3
 \ll m^4 R^{3s/2}. \tag{15}
$$
Indeed the circles with centers in $B\cap Q$ and regular radii number $O(ma_B)$ and have at most two through any pair of different locations. At most $O(m^2a_B^2R^{1-\xi})$ pairs of circles intersect, since their radii differ by at most $2R$, allowing (11). Apply A (2.2) on dyadic degrees through $\min(a_B,2D)$ and sum against the cube of the degree. This proves the first estimate for the higher degrees. For the second, (7) gives $\sum_B a_B^2\ll m^2 R^s$ and $\max_B a_B\ll m R^{s/2}$. Also $R^{1-s/2-\xi}\log(2D)=R^\xi\log(2D)$ is bounded, including where $R=m^{-1/5000}$.

There are at most $d(U)^2$ choices for $x,y$. For every width, $z'$ lies within $O_b(R)$ of their line, hence in a collection of $O_b(1/R)$ squares for that pair. Those squares with $d_B(U)\le j_0$ give only $O_b(1/R)$ choices in total, so their record count is $O(m^4/(DR))$ by (14) with $j=2$. Counting these squares separately avoids the bounded-degree term in A (7.12). For the other squares, Hölder first over squares and then over $U$ bounds their record count by
$$
 O\left(R^{-2/3}
       \left(\sum_U d(U)^3\right)^{2/3}
       \left(\sum_U\sum_{B:\ d_B(U)>j_0}d_B(U)^3\right)^{1/3}\right)
 \ll m^4 R^{s/2-2/3}.
$$
Write $\gamma=s/2-2/3>0$. Summing over the dyadic ranges, using $R\ge D^{-3/4}$ for the first term and $R^\gamma\le D^{-3\gamma/4}+m^{-\gamma/5000}$ for the second, gives the upper bound
$$
 O\left(m^4\big(K^{-1/4}+K^{-3\gamma/4}+L m^{-\gamma/5000}\big)\right).
$$
By (13), $T(1+\log T)^4\gg L^{3s/8-1/2}$. This holds for every fixed $3/2<s<2$ on a subsequence of any proposed growing sequence. Since $m\gg n$, applying this to any sequence violating $T\ge(\log n)^{1/4-\epsilon}$ with fixed $\epsilon>0$ and then choosing $s$ sufficiently close to two gives a contradiction. This proves the lower bound in (1), in particular $T\to\infty$.

## 8. Rigidity of all positive-proportion isometries

We may now use (4)–(5) without a bounded-$T$ exception. They give $\gg T$ distinct rotations about $c$ with at least $\delta_0 n$ hits for a fixed $\delta_0>0$, by summing returns over sites and using $|\mathcal S|=O(T)$.

Fix $0<\delta\le1$ and take any isometry $h$ with at least $\delta n$ hits. For at least $\delta n/2$ matched sites $x$, both $x$ and $hx$ have $\gg_\delta T$ returns from $\mathcal S$ by (5), using exceptional fraction $\delta/4$. For each such $x$ and independent choices of $r,s\in\mathcal S$ with $rx,shx\in P$, the motion
$$
 g=shr^{-1}
$$
takes $rx$ to $shx$. This gives $\gg_\delta nT^2$ incidences with multiplicity of the pair $(r,s)$. For a fixed pair the sites $rx$ are distinct. Since there are $O(T^2)$ pairs, $\gg_\delta T^2$ pairs give motions with $\gg_\delta n$ hits. If $h(c)\ne c$ these motions are different for different pairs, since $g(c)=sh(c)$ determines $s$ and then $g$ determines $r$. This contradicts (2) for large $T$. Hence every such $h$ fixes $c$, and the nonidentity rich rotations give uniqueness.

Finally, take the supremum defining $\log T$ restricted to families having pairwise distinct images of $c$. This condition passes to subfamilies. The near-maximizer argument in §1 again gives a positive fraction of ordered pairs $g,h$ whose relative motions $g^{-1}h$ have a fixed positive proportion of hits. Each must fix $c$ by the result just proved, so $g(c)=h(c)$ and only diagonal pairs can occur. This bounds the family size and hence the restricted entropy deficit by an absolute constant.

The estimates force a common rotation center and increasingly many returns about it. They allow the number of rotations to grow much more slowly than $\sqrt n$. Nor do they require the subgroup in §3 to be torsion. These are obstructions to applying the regular-polygon threshold directly.
