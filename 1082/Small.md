# An alternative treatment of orders 20 and 23

This replaces the external small-order computation used at the start of **Through100.md**. It uses the classical classification of convex polygons at equality, the published classification of maximum planar six-distance sets and an extra interval check. It needs no exhaustive enumeration of 20- or 23-point configurations.

Assume a smallest counterexample to $D(P)>7n/20$ among $n\ge4$. The uniform bound in **Finite.md** leaves only $(n,k)=(20,7),(23,8)$ below 24, where $k=D(P)$. In both cases the hull has $h\le2k-1$ vertices. Indeed Altman's theorem gives $h\le2k+1$. At either $h=2k$ or $2k+1$, equality in the convex polygon distance theorem forces all hull vertices onto one circle by [Altman and Fishburn's classification as stated in *Convex polygons with few intervertex distances*](https://www.sciencedirect.com/science/article/pii/092577219400020V). There are at least two interior points. One is not the center of that circle and sees at most $k-1$ distances, since the diameter has both ends on the hull. Each of its distance circles meets the hull circle at most twice. Thus $h\le2(k-1)$, a contradiction.

## Twenty points

The diameter graph on the hull admits a vertex cover of size at most $\lceil h/2\rceil\le7$. To see this, each connected component has at most as many edges as vertices by applying the diameter count to its vertex set. It therefore has at most one cycle. Disjoint diameters cross, since otherwise the diagonals of their convex quadrilateral would have sum strictly greater than two diameters by the strict triangle inequality at the intersection. In particular no odd cycle can coexist with a disjoint edge. Such an edge's line would have to put consecutive cycle vertices alternately on opposite sides. Thus deleting at most one vertex leaves a bipartite graph. The deleted vertex together with a smaller color class gives the asserted cover.

Delete the cover. At least thirteen points remain, using at most six distances, all strictly smaller than the original diameter. There must be exactly six since at most twelve planar sites can use five or fewer. By [Szöllősi and Östergård, Theorem 4.6 and Table 1](https://arxiv.org/pdf/1804.06040), there are exactly thirteen points, forming a regular 13-gon. Their other two equality configurations have collinear triples.

Normalize this polygon to the unit circle and put $\theta=\pi/13$. Some deleted point $x$ is not its center. The thirteen vertices occupy at least seven distance circles about $x$ and therefore exactly seven. A repeated distance forces $x$ onto a symmetry axis of the polygon. Its seven distinct squared distances in increasing order are consequently
$$
 1+r^2-2r\cos((2i+\delta)\theta),\qquad
 i=0,\ldots,6,\qquad \delta\in\{0,1\},
$$
where $r=|x|>0$. The first six have to equal the six polygon squared chord lengths $2-2\cos((2i+2)\theta)$ in that order, since only the diameter was lost. Subtract consecutive identities for $i=0,1$ to get
$$
 r\sin((2i+\delta+1)\theta)=\sin((2i+3)\theta).
$$
Eliminating $r$ would give $\sin((2-\delta)\theta)\sin(2\theta)=0$ by the product-to-sum formula. Both factors are positive. This excludes order twenty.

## Twenty-three points

Apply the estimates of **Through100.md** unchanged with $n=23,k=8$, using the improved bound $j\le h\le2k-1=15$ for the least frequent length. Only the enumeration range needs to change. The diameter-degree and moment inequalities in that note remain valid with their original weaker parameters. The extra check `python3 check_23.py` closes the remaining case in 927 boxes at depth at most 13.

The dependencies are acyclic. The analytic inequalities of **Through100.md** apply directly to any smallest counterexample, including one at 23. The two cases here provide its initial exclusions, after which the bound through 100 follows from the remaining computation.

