# How far out can the two largest distances lie?

Keep the normalization of [Tail.md](Tail.md), in particular $r_x=|x|^2-1$, $\sum_x r_x=0$, $t=n^{-1}\sum_x r_x^2$. Let $v=(d^2/4-1)_+$ for a length $d$. The following proofs work without the no-three-collinear condition.

**First bound.** If $n\ge8$ and every deletion of two vertices preserves $d$, then
$$
 v^2\le(n-6)t/6.
$$
This improves the five-point estimate used in [Integer.md](Integer.md).

Assume $v>0$. In the graph of length $d$, the minimum size of a vertex cover is at least three, and every edge satisfies $r_x+r_y\ge2v$. A set of $b<n$ vertices with sum of centered radii $s$ satisfies $s^2\le b(n-b)t$, by centering its indicator and applying Cauchy–Schwarz. So three disjoint edges give the bound immediately.

If there are no three disjoint edges, König's matching theorem shows that the graph is nonbipartite. A shortest odd cycle has length three or five. In the five-cycle case let $S$ be its vertex set. The five-cycle Laplacian has eigenvalues $2-2\cos(2\pi j/5)$ for $0\le j\le4$, by using the powers of the fifth roots of unity. Thus
$$
 \sum_{x\in S}|x|^2\ge\frac{10d^2}{5+\sqrt5}=L(1+v),
 \qquad L=10-2\sqrt5.
$$
For a triangle with a disjoint edge the same inequality holds on their five vertices. Indeed the triangle alone contributes at least $d^2$ by the centroid identity and the edge at least $d^2/2$, giving $6(1+v)$. In both cases $v\le(n-L)/L$, so
$$
 \frac{\sum_{x\in S}r_x}{v}\ge L+\frac{L-5}{v}\ge\frac{L(n-5)}{n-L}.
$$
Consequently $v^2\le 5(n-L)^2t/[L^2(n-5)]\le(n-6)t/6$. The last step follows from
$L^2(n-5)(n-6)-30(n-L)^2=(L^2-30)n(n-8)\ge0$.

For a triangle with no disjoint edge, each triangle vertex has an outside neighbor, since otherwise the other two vertices cover all edges. Choose such a neighbor for each vertex. Two choices coincide, or we have three disjoint edges. The two corresponding triangle vertices support two equilateral triangles sharing their common side. The opposite vertices $B,D$ have separation $\sqrt3 d$, whence $r_B+r_D\ge4+6v$. The two-element estimate yields $v^2\le(n-2)t/18\le(n-6)t/6$.

## Second bound

Let $n\ge9$ and suppose that deleting any five vertices cannot erase two labels. For the second-largest distance $d$, and hence for all smaller ones, we have
$$
 v^2\le(n-8)t/8.
$$

The conclusion is immediate for $v=0$, so assume $v>0$. Consider the graph of lengths at least $d$. Its minimum vertex cover has size at least six. Four disjoint edges suffice by the centered indicator argument. Otherwise the maximum matching has size three, since the endpoints of a maximal matching cover every edge. Thus the cover number is six and the independence number is $n-6$.

By the Tutte–Berge formula there is a vertex set $X$ with $o(G-X)-|X|=n-6$, where $o$ counts odd components. Taking an independent vertex in each component yields $n-6\ge\#\mathrm{components}(G-X)\ge o(G-X)$. Thus $X$ is empty, every component is odd, and all are complete, since two nonadjacent vertices in one component would increase the independent set.

The nontrivial components have $b$ vertices in total with $7\le b\le9$, since $\sum_C(|C|-1)=6$ and each nontrivial summand is at least two. Their total squared radius is at least $\sum_C (|C|-1)d^2/2=12(1+v)$ by the centroid identity. Their total centered radius is at least $12v$. The case $b=n$ is impossible if $v>0$. Otherwise $144v^2\le b(n-b)t\le9(n-7)t\le18(n-8)t$.

Both deletion hypotheses follow for a smallest counterexample to $D(P)>0.35n$ among $n\ge4$ once $n\ge9$, since a deletion of $j$ points loses at most $0.35j$ labels. The first bound suffices for the calculation in [SevenTwentieths.md](SevenTwentieths.md). Both bounds enter [Diameter.md](Diameter.md), where the deletion coefficient is $0.3504$ and the same two integer loss conditions hold.
