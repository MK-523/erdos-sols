# Why the standard two-star pairing loses on eleven vertices

**Claim.** Let Alice open $uv$ on $K_{11}$. Consider any Bob strategy subject to these restrictions.

1. He starts on the other nine vertices. He answers a core edge with a core edge whenever one remains.
2. When Alice opens a fresh pair $ui,vi$, he takes its other member.

Here the **core** consists of the edges between the nine vertices outside $\{u,v\}$. There is no restriction on how Bob chooses legal core moves or his first move after the core is full. Alice has a strict win against every such strategy.

## The strategy

Alice plays only in the core until all its edges are gone. Within the core she is the second player, so she can use the [nine-vertex blocking strategy](../Weak/) with colors reversed. Bob's blue graph $B$ then has 18 edges and no four-clique. Alice takes the last core edge because there are 36.

By the coloring lemma below, partition the nine vertices into four blue-independent sets, allowing empty sets. At least one has three or more vertices. Group these four sets into two pairs of sets, giving parts $L$ and $R$. Neither part contains a blue triangle, since two vertices of any triangle there would have the same color. At least one part contains a red triangle.

Bob gets the first free spoke. Exchange the names of the two parts if necessary so that this spoke is one of the edges $vi$ for $i\in L$ or $ui$ for $i\in R$. Alice takes its mate. In each remaining fresh pair she takes $ui$ for $i\in L$ or $vi$ for $i\in R$. The rule forces Bob to take the other edge.

The red triangle extends to a four-clique using its part's red center. No blue four-clique lies in the core. None can use both centers, since $uv$ is red. A blue four-clique using just one center would need a blue triangle within a part. Thus Alice wins by at least one.

This concerns the specific response rule in the distance-two argument of [Malekshahian and Spiro, Proposition 6](https://arxiv.org/abs/2410.18304). In that argument Bob has a strict winning strategy as first player in the core. Here he does not. The result leaves open what Bob can force if he changes how he plays the spokes or the order of play.

## Coloring lemma

Every four-clique-free graph $B$ on nine vertices is four-colorable. The edge count is irrelevant.

By $R(3,4)\le9$ choose an independent triple $T$ in $B$. Write $H$ for the red graph on the other six vertices. Its independence number is at most three.

* If $H$ has a triangle $U$, the three vertices outside $T\cup U$ use at most three colors. If they need only two, use a fresh color for each of $T,U$. If they form a blue triangle, give $T$ a fourth color. Each vertex in $U$ misses a blue adjacency to at least one of the three vertices of the blue triangle, or there would be a blue four-clique. Give it that vertex's color. These choices are independent because $U$ has no blue edge.
* If $H$ has a perfect matching, its three matched pairs and $T$ give the four independent sets.

It remains to consider a triangle-free $H$ with no perfect matching. Take a maximum matching. Its unmatched vertices form an independent set of even size, so there are exactly two of them, $a,b$. Write the matched edges as $cd,ef$. Each has an endpoint with no neighbor among $a,b$. Indeed, neither $a$ nor $b$ can be adjacent to both endpoints, and if they hit different endpoints we can replace the edge by two edges. Take $c,e$ to be the endpoints missing both.

Now $ce$ is red, since otherwise $a,b,c,e$ would be independent in $H$. Both $d$ and $f$ must have neighbors in $\{a,b\}$. For example $d$ misses $e$ by triangle-freeness, so it cannot also miss both $a,b$. If $d,f$ hit distinct unmatched vertices we get a perfect matching using $ce$. Therefore both see just the same unmatched vertex, say $a$. This forces the red five-cycle $a,d,c,e,f,a$ with the remaining vertex $b$ isolated. Any chord would give a triangle.

The blue complement on these six vertices consists of a five-cycle with a universal hub $b$. Color the cycle with three colors and give the hub the fourth. Each vertex of $T$ missing $b$ in blue can reuse its color. For a vertex of $T$ joined to $b$ in blue, its blue neighbors on the cycle form an independent set, since an adjacent pair would give a blue four-clique. There are at most two such neighbors, leaving a cycle color available. Again the choices on $T$ are independent.

## Verification in Lean

[ColorNine.lean](../Erdos778/ColorNine.lean) proves the separation needed in the tied case with both scores equal to three. [Reverse.lean](../Erdos778/Reverse.lean) relates this condition to legal completions of the pairs, including the first spare spoke. [Paired.lean](../Erdos778/Paired.lean) combines this with the [nine-vertex blocking result](../Erdos778/BlockNine.lean).

[The Lean run](https://github.com/MK-523/erdos-sols/actions/runs/51908288536) checked `Erdos778.defeats_pairs` in [NineNative.lean](../NineNative.lean). The strategy on the nine-vertex core uses native evaluation. The general implication from an accepted table uses only the standard Lean axioms.

The [fixed partially played example](README.md) is separate and allows Bob to choose his responses freely from that position.
