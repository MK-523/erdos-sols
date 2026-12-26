# An exact test for interleaving two ray orders

Take any orders on the nonnegative and negative integers given by natural ranks $t$ injective on each ray separately. Ranks may have gaps. Can the lists be interleaved into a four-term-free one-sided permutation, preserving each internal order?

Consider progressions $a,b,c,d$ with either sign of nonzero step. Call one *live* if each adjacent pair on the same ray is in increasing rank order. In a live crossing, let $x,y$ be the consecutive terms where it changes sides. Write $y\to x$ for the requirement to list $y$ before $x$.

**Theorem.** An interleaving exists if and only if both conditions hold.

1. No live progression stays entirely on one ray.
2. There are no two requirements $y\to x$ and $z\to w$ with $x,z$ on one ray and $w,y$ on the other, where $t(x)\le t(z)$ and $t(w)\le t(y)$.

Each obstruction involves at most eight values. There is no binary, triple avoidance or growth assumption. The conditions must hold for *all* progressions. The two orders themselves must have natural ranks.

## Why the output is one-sided

Necessity follows because a progression changes rays at most once. A live crossing must be broken at the change. A forbidden pair would force $y$ strictly before $x$, then $z$ no earlier than $x$, then $w$ strictly after $z$ but no later than $y$.

For sufficiency, **every** point $y$ forces $y\to x$ for arbitrarily distant $x$ on the other ray. Choose a magnitude threshold greater than $2|y|$ and greater than the magnitudes of all points on its ray with rank at most $t(y)$. Take $z$ of least rank on that ray beyond the threshold. Then $2z-y$ lies still farther out, so
$$t(y)<t(z)<t(2z-y).$$
The progression $2y-z,y,z,2z-y$ forces $y\to 2y-z$. The threshold can be increased without bound.

For each $x$ let $m(x)$ be the least nonnegative integer strictly greater than all $t(y)$ for which $y\to u$ with $u$ on the ray of $x$ and $t(u)\le t(x)$. Take zero for an empty family. Choose one requirement $x\to w$ by the preceding paragraph. Every $y$ in the definition must have $t(y)<t(w)$ by condition 2.

Set
$$r(x)=2\big(t(x)+m(x)\big)+\mathbf 1_{x\ge0}.$$
On each ray $m$ is nondecreasing in the prescribed order, so $r$ is strictly increasing. The rays have disjoint rank parities. If $y\to x$, then $t(y)<m(x)$ and $m(y)\le t(x)$, again by condition 2. Adding gives $r(y)<r(x)$. Thus all requirements hold. Listing points in increasing $r$ gives a bijection from the nonnegative integers because these injective ranks are natural numbers.

[Merge.lean](Merge.lean) verifies both directions for natural ranks, the outgoing requirements, the automatic finite bound, the rank formula and the conversion to a one-sided bijection.

The remaining problem is to construct two ray orders passing the test, or show that every pair fails it.
