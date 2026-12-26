# Rotations of bounded rank in a hypothetical family of counterexamples

**Proposed structural theorem, conditional on the spatial transfer.** Suppose $|P|=n\to\infty$, no three sites are collinear and $D(P)<\lfloor n/2\rfloor$. There is an absolute $r$ such that each set in the sequence admits a center $O$ and a finitely generated subgroup $\Gamma$ of the complex unit circle of rank at most $r$. Both can vary with $P$. Partition the noncentral sites by
$$
 x\sim y\quad\Longleftrightarrow\quad (x-O)/(y-O)\in\Gamma .
$$
Write $B$ for the number of classes and $M$ for their maximum size. Then the choices can be made with
$$
 \sqrt n\ll B=o(n),\qquad M\ll \sqrt n.
$$
Thus for every fixed $j$ all but $o(n)$ points belong to classes of size at least $j$. The same group works on every circle. Its rank counts the free generators after quotienting out the torsion subgroup. That finite subgroup can have arbitrarily large order.

This refines [SpatialTransfer.md](SpatialTransfer.md). The argument uses the proofs there and in [Motion.md](Motion.md), including their dependence on Avezzano's [preprint on problem 98](https://hexagonmath.org/pdf/2612.05244v1), denoted A. The bounds $M\ll_r\sqrt n$ and $B\gg_r\sqrt n$ below hold separately for **every** center and group of bounded rank in a counterexample. Those two bounds use neither the spatial transfer nor the line condition.

## 1. Failure of uniform entropy growth

For $X$ uniform on $P$ and $G$ independently uniform on a nonempty set of at most $n^2$ direct isometries, put $s(G)=H(GX)-\log n$. Here $H$ is Shannon entropy in nats. Define
$$
 F(P)=\max_G(H(G)-4s(G)).
$$
Only the partition of finitely many images into equal locations and the family size affect the expression, so a maximum exists. We claim $F(P)\to\infty$.

If $F(P)$ were bounded along a subsequence, (2) of [Motion.md](Motion.md) would hold by assumption, including after reflection by conjugating the motions. Continue from that equation through the end of that note. This supplies the motion bounds and rules out a positive fraction with the indicated spatial pair bound. But [SpatialTransfer.md](SpatialTransfer.md) produces precisely this fraction. Its use of $R(P)\ge\alpha n$ can be removed here. In §2 it is used for the motion bounds, just supplied, and for a bound on the number of sites on a circle. For the latter apply the preliminary estimate of [RichCircle.md](RichCircle.md) with exponent $6/7+\varepsilon<0.99$, valid because we are below the half bound. The other steps use no lower bound on $R(P)$. This proves the claim subject to the transfer.

## 2. Extracting a common center

Take a maximizing $G$ with support of size $T$, necessarily tending to infinity. The posterior argument and extraction in A §§2.2–2.3, with the modifications in [Motion.md](Motion.md), apply up to the point where the fixed-image class bound is needed. More precisely the posterior argument needs only line caps and a linear label count. It gives $s(G)=O(1)$. The extraction uses the $3n^3$ comparison bound, and the translation argument uses the line condition. It gives a set $B_0$ of inverses of members of the support with
$$
 b=|B_0|\gg T,\qquad |B_0 B_0^{-1}|\ll b,
$$
and with at most $O(1)$ members having any given rotation part.

Use A's symmetric set $E\subset B_0^{-1}B_0$ of products with at least $cb$ representations, for a sufficiently small fixed $c>0$. As there, $|E|\gg b$ and $|E^4|\ll b$. A rotation part occurs only $O(1)$ times in $E$ by fixing the first member of a representation and counting possible second members. Take a nontranslation $g\in E$ with fixed point $x$. Its conjugates by $E$ have the same nontrivial rotation part, with distinct conjugates indexed by the images of $x$. Multiply on the right by one member of $E$ per rotation part. The resulting elements of $E^4$ are all distinct, by first reading the rotation part and then canceling. Hence $|\{ex:e\in E\}|=O(1)$.

Some $y$ is therefore the image of $x$ under $\gg b$ elements of $E$. Counting their representations as $v^{-1}w$ gives $\gg b^2$ pairs in $B_0^2$ with $wx=vy$. Fix one $v$ leaving $\gg b$ such $w$. The corresponding $w^{-1}$ in the original support all send $O=vy$ to $x$. Postcompose these maps by the inverse of any one of them to obtain rotations about $O$ with multiplier set $Z$ of size $t\gg T$, containing 1. Moreover
$$
 |ZZ^{-1}|\le |B_0 B_0^{-1}|\ll t ,
$$
since ordered quotients of the rotation parts are realized among the rotation parts of $B_0 B_0^{-1}$.

If $U$ is uniform on $Z$ independently of $X$, then
$$
 H(O+U(X-O))\le\log n+O(1).
$$
Indeed condition $G$ on membership in this subfamily and on its complement. Both conditional image entropies, when defined, are at least $\log n$, by conditioning again on the individual motion. Their weighted average is at most $H(GX)=\log n+O(1)$, and the subfamily has probability bounded below. Postcomposition preserves entropy.

## 3. Rank and occupied classes

Let $\Gamma=\langle Z\rangle$. Its rank is absolutely bounded. Here are details to allow large torsion. In additive notation, $|Z-Z|\le Kt$ gives $|Z+Z|\le K^2 t$ by the Petridis argument in A §2.3. Map onto the free quotient $\mathbb Z^d$ and let $S_i$ be the set of points whose fiber contains at least $i$ members of $Z$. Since $Z$ contains the identity, $S_1$ affinely spans $\mathbb R^d$. The fiber of $Z+Z$ above each point of $S_i+S_1$ has at least $i$ members. Thus
$$
 |Z+Z|\ge\sum_{i\ge1}|S_i+S_1|\ge(1+d/2)\sum_i|S_i|.
$$
For the second inequality, take a nonempty $S_i$ of affine dimension $e$ and triangulate its convex hull with all its points as vertices. Such a triangulation results by adjoining points to an initial spanning simplex, subdividing at points in the hull and coning the visible boundary facets at exterior points. Every vertex has at least $e$ neighbors. Its vertices and the distinct edge midpoints therefore give at least $(1+e/2)|S_i|$ points of $(S_i+S_i)/2$. Choose another $d-e$ points of $S_1$ extending the affine span. Their translates of $S_i$ lie in separate cosets of its direction space, disjoint from $S_i+S_i$. This proves the inequality, so $d\le2K^2$.

Let $m_i$ be the sizes of the occupied noncentral classes for $\Gamma$. Any noncentral output of the random rotation in §2 has at most $\min(t,m_i)$ preimages among the $tn$ possible pairs when its class is $i$. Given a source other than $O$ the multiplier is unique. The output mass of this class is $m_i/n$, and the point $O$, if present, has probability $1/n$. Therefore
$$
 \sum_i\frac{m_i}{n}\log^+(t/m_i)\le H(O+U(X-O))-\log n=O(1).
$$
In particular the classes of size below $\sqrt t$ contain $O(n/\log t)$ sites, and the rest number at most $n/\sqrt t$. This proves $B=o(n)$.

## 4. A square-root upper bound on each class

Fix any center and subgroup of rank at most $r$. We use the [Evertse–Schlickewei–Schmidt theorem](https://arxiv.org/abs/math/0409604) that a nondegenerate linear equation in a fixed number of variables from a multiplicative group of bounded rank has a bounded number of solutions, uniformly in its nonzero coefficients. We apply it to equations with nonzero constant term after division by one summand.

For any two *different* unordered pairs of positive radii, the coincidence equation of squared lengths on two cosets of $\Gamma$ has the form
$$
 H+BX+B'X^{-1}+DY+D'Y^{-1}=0,\qquad X,Y\in\Gamma ,
$$
with four nonzero coefficients and either $H\ne0$ or $BB'\ne DD'$, by the cosine formula. We claim there are $O_r(1)$ solutions. Partition the nonzero terms into minimal vanishing subsums. There are boundedly many partitions. For each one, within each block divide by one term. The theorem gives boundedly many choices for the ratios of the monomials in that block, since their joint group is a homomorphic image of $\Gamma^2$, of rank at most $2r$.

The exponent differences within blocks together span dimension two. Otherwise all blocks lie on parallel lines in the exponent set. When $H\ne0$, the origin must be paired with an axis point, leaving singleton points on the perpendicular axis, impossible. Without the origin, the only possibilities are two parallel pairs of sides of the diamond. Cancellation in the two pairs would force $BB'=DD'$. Thus the ratios include two independent monomials. Their values determine $X,Y$ up to boundedly many choices by the nonzero determinant, proving the claim.

Let $N$ be the noncentral population. There are at least two positive radii and $2D(P)\le N-1$, by the one-circle argument in [Regular.md](Regular.md). Choose a pin on each of two different radii and count the two lists to all other noncentral points. For the pair of the two pin radii discard the orientation with fewer entries, at most $N/2$. The retained total is at least $3N/2-2$. For each unordered radius pair, each length occurs at most twice. At a given length with total multiplicity $h$ the number of pairs of entries from different radius pairs is at least $h-2$ if $h\ge2$, by counting the partners of any one entry. Consequently there are at least $N/2-1$ such pairs. On the other hand, breaking both lists into target classes gives at most $2B$ lists of distinct direction ratios in cosets. By the coincidence claim there are $O_r(B^2)$ pairs. This yields $B\gg_r\sqrt N$.

Finally take one pin from each of $\ell=\min(B,\lceil\sqrt N\rceil)$ distinct classes and measure from each to all members of a largest class, omitting a pin itself. There are at least $\ell M-1$ entries. Within one radius pair, ratios from different pins lie in disjoint cosets, so again a length occurs at most twice in that pair. The same argument gives
$$
 \ell M-1\le 2D(P)+O_r(\ell^2).
$$
Since $\ell\gg_r\sqrt N$, this gives $M\ll_r\sqrt n$, as required.

The argument still allows a growing number of classes, each with a growing number of points. Eliminating such configurations is a remaining obstacle to the unrestricted half bound.
