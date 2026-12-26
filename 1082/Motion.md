# A restriction involving distances from an arbitrary center

Let $P$ be a set of $n$ points in the plane, no three collinear. Define
$$
 R(P)=\min_{z\in\mathbb R^2}|\{|x-z|:x\in P\}|.
$$
Include radius zero. The center need not belong to $P$.

**Proposed result.** Fix $C,A,\alpha,\beta>0$. Suppose $D(P)\le Cn$, and some $Q\subset P$ with $m=|Q|\ge\beta n$ can be moved by a similarity into the unit disk so that
$$
 m^{-2}\#\{(x,y)\in Q^2:|x-y|\le r\}\le A r^{7/4}
 \quad(m^{-1/1000}\le r\le 4). \tag{1}
$$
Then $R(P)<\alpha n$ for all sufficiently large $n$. In particular along such a sequence $R(P)=o(n)$. This conclusion concerns all of $P$, even if (1) holds only on a fixed positive fraction. It does not require a uniform bound on the number of points on a circle.

This argument uses David Avezzano, [*Distinct distances determined by planar sets in general position*, 20 December 2026](https://hexagonmath.org/pdf/2612.05244v1), abbreviated **A**. The reference treats no three collinear and no four concyclic. Its statement does not apply directly. We use the entropy argument in §§2.1–2.4 and the flat-triangle argument of §7 with the changes below. The formal verification reported there does not cover these changes.

## 1. Three counting facts

Assume $R(P)\ge\alpha n$, taking $0<\alpha\le1$. Set $\mathcal D$ equal to the positive distances of $P$. Uniformly in $n$ we have the following estimates.

1. The number of ordered pairs of ordered nondegenerate segments of equal length is at most $3n^3$. Indeed $a_{xd}$ counts targets at distance $d$ from $x$, and $\sum_{x,d}a_{xd}^2\le3n(n-1)$ by perpendicular bisectors. Apply Cauchy–Schwarz to $\sum_d(\sum_x a_{xd})^2$.
2. For any location $U$ set $d(U)=|\{y\in P:|U-y|\in\mathcal D\cup\{0\}\}|$. Then $\#\{U:d(U)\ge j\}\ll n^4/j^3$ for $3\le j\le n$. This is A (2.4). The circles have centers in $P$, at most two through any two distinct locations, by the line condition. For bounded $j$ count intersections of two positive-radius circles, since the zero radius adds at most one. In particular $\sum_{d(U)\ge3}d(U)^3\ll n^4\log(2n)$.
3. Let $D$ be any set of at most $Kn$ locations. Fix two locations $p,q$. In a family of direct motions $g$ with $gp=q$ and $|gP\cap D|\ge(1-\alpha/4)n$, each motion accounts for at least $\alpha n-1-\alpha n/4$ different nonzero radii about $q$. To bound the number of motions, choose **one representative in $P$** on each nonzero radius about $p$, the same representatives for all motions. At least $\alpha n-1-\alpha n/4$ of these representatives go to $D$ for each motion. Each image determines its source by its radius and then determines the motion by the fixed assignment. Hence there are at most $2K/\alpha$ motions for large $n$. The same estimate holds if the source set is reflected first.

## 2. The entropy argument with representatives

For $G$ uniform on at most $n^2$ direct motions and $X$ independently uniform on $P$, put $s(G)=H(GX)-\log n$ with Shannon entropy in nats. Then
$$
 H(G)\le4s(G)+O_{C,\alpha}(1). \tag{2}
$$
Here is the reduction to A. First maximize $H(G)-4s(G)$ up to an additive one over translations, then repeat with direct motions. The posterior argument of A §2.2 requires only the line cap. Indeed each line has probability at most $2/n$ under $GX$, each atom at most $1/n$, and two images under the same motion are at distance in $\mathcal D\cup\{0\}$. Thus $s(G)=O_C(1)$ at a near-maximizer by that argument.

For clarity, put $\epsilon=\min(1/10,\alpha/4)$. Take $K$ so large that the atoms of $GX$ of mass at least $1/(Kn)$ carry at least $1-\epsilon/10$ of the probability, using Markov on $-\log(n\Pr(GX))$. Their set $D$ has size at most $Kn$ and line cap $2K$. Keep motions hitting $D$ on at least $(1-\epsilon)n$ sites, retaining at least nine tenths. All constants below may depend on $C,\alpha$.

As in A, Cauchy–Schwarz on $D$ gives a positive fraction of pairs with at least $\delta n$ common images for some fixed $\delta>0$. The set of relative motions with this many hits has size at most $n^2$ for large $n$ by fact 1 divided by $\delta n(\delta n-1)$. For the uniform law on it, A (2.3) gives entropy increase $O(1)$, since the incidence estimate uses only line caps. Consequently its size is at most a constant times the size of the retained family, by near-maximality. This is the input for A (2.6).

The translation part of A §2.3 uses the absence of three-term progressions in $P$. Its conclusion on translations into a fixed target with a line cap also applies after rotating the input. Thus among retained motions any given rotation part has bounded multiplicity. For the other class bound in A §2.3, use fact 3 above in place of the circle cap on $D$. Both bounds pass to inverses. The small product set argument and conjugation of a nontranslation in A §2.3 now give (2). In particular the extracted set of motions has bounded size, since otherwise conjugation yields linearly many different fixed points at a common rotation, and multiplication by representatives of linearly many rotation parts contradicts the linear fourth-product bound there.

Writing $k(g)=|P\cap gP|$, this proves the same consequences as A (2.7) and (2.8),
$$
 \#\{g:k(g)\ge a\}\ll (n/a)^{12}\quad(2\le a\le n),\qquad
 \sum_t m_P(t)^{1/4}\ll n^3\log(2n), \tag{3}
$$
where $t$ runs over ordered distinct triples and $m_P(t)$ counts copies with the same ordered lengths. For the first apply fact 1 and the image entropy argument of A §2.4. For the second, fixing an ordered edge still leaves at most $n(n-1)$ preimage edges, enough to apply (2) to maps of a fixed orientation. Each gives a unique preimage triangle and conversely, by noncollinearity. Use fact 2 on the union of images as in A. Reflections of the input satisfy the same hypotheses.

## 3. Why a subset suffices

Use A §7.2 on **the full set $P$**. In (7.3) one can again use $n(n-1)$ instead of $3n$ possible preimage edges. The rest of that argument needs only (2), (3), fact 2 and uniqueness of the isometry on a noncollinear triple. For every $\eta>0$, all but at most $\eta n^3$ ordered triples therefore have at most $C_\eta\log(2n)$ copies. Taking $\eta$ smaller by a factor $\beta^3$ and changing the logarithmic constant proves A (7.2) on $Q$, since a triple has no more copies in $Q$ than in $P$. This avoids assuming the radius lower bound passes to subsets.

We now apply A §§7.3–7.5 to $Q$ with its own distance list of size at most $(C/\beta)m$. The following are the hypotheses used at each step.

* The window estimate (7.4), strip weights (7.6), regularity test (7.7) and length count (7.9) require only (1) and the list size. The choice of fourth sites in (7.10) uses the transferred estimate (7.2).
* As in §7.4, there are $\gg m^3\log(2m)$ comparisons of congruent flat triangles, with no repeated ordered pair over all widths. Put $K_0=\sqrt{\log(2m)}$. Comparisons with fewer than $K_0$ hits in $Q$ cost at most $3m^3 K_0$ by fact 1 applied to $Q$. This replaces the pointwise bound on how many targets a pin sees at one radius.
* The records in §7.5 consequently number $\gg m^4\log(2m)$ with multiplicity. The preimage bound uses (7.10), leaving $\gg m^4$ distinct records. The upper bound there uses (1), regularity, and circle incidences with at most two circles through any pair of locations, since their centers lie in $Q$. For dyadic richness $D\ge K_0/2$, (7.13) gives $O(m^4 D^{-5c/24})$ with $c=1/10000$. Summation gives $o(m^4)$, a contradiction.

This proves the stated restriction by reduction to the indicated arguments of A. It isolates two obstacles for arbitrary sets. Condition (1) may fail on every positive fraction, or there may be a center with sublinearly many radii. It does not follow from (1) alone that a fixed circle contains a positive fraction of the set.
