# A deletion obstruction proportional to the degree loss

## Main result

Let $G$ be a simple four-cycle-free graph on $N=k^2$ vertices, regular of degree $d=k-c$. Its defect graph joins distinct vertices with disjoint open neighborhoods. Assume the defect graph has $2(c-B)$ classes of cliques as in [Net11Frame.lean](lean/Net11Frame.lean). In each class there are d pairwise disjoint cliques of size at least $d+1$. Cliques from different classes have at most one vertex in common.

**Theorem.** For nonnegative integers with

$$418c^2\le k,\qquad 4B+2p+3\le c,$$

every simple four-cycle-free H on the same vertices with minimum degree at least $k-p$ satisfies

$$|E(G)\setminus E(H)|\ \ge\ ck^2/14.$$

This counts undirected deletions. There is no restriction on how many edges are added or on the degree sequence of H. It applies to every labeling of H. In particular no such G is a subgraph of such an H. The number of required deletions per vertex grows linearly with c throughout the indicated range.

[Linear11.lean](lean/Linear11.lean) proves the integer version $ck^2\le 7f$, where f counts **ordered** deletions. The theorem requires actual clique classes in G. It does not apply that hypothesis to every regular graph.

## Charging lost walks

Write $f_x=|G(x)\setminus H(x)|$, $A_x=H(x)\setminus G(x)$ and $f=\sum_x f_x$. Thus $f=2|E(G)\setminus E(H)|$. For $y\in A_x$ let $W_G(x,y)$ be the number of three-step walks in G. The key inequality is

$$\sum_x\sum_{y\in A_x} W_G(x,y)\ \le\ (d+2M)f,\qquad M\ge\max_x |A_x|.$$

Here is the proof.

1. A walk $x,u,v,y$ with $y\in A_x$ has four distinct vertices because xy is absent in G. At most $f_x+f_y$ walks per added ordered edge lose their first or last edge. For a specified removed first edge, two possible v would give u and y two common neighbors in G. The other endpoint is symmetric. See [Diff11.lean](lean/Diff11.lean).
2. All other such walks must lose their middle edge uv, since the four edges would otherwise form a four-cycle in H. For fixed x, u and v, at most one y qualifies. Two would give x and v two common neighbors in H. Therefore the total cost at x of these walks is at most $\sum_{u\in G(x)} f_u$. See [Charge11.lean](lean/Charge11.lean).
3. Sum over x. Regularity charges each $f_u$ exactly d times in the middle term. Symmetry of the added edges bounds the two endpoint terms by $2Mf$. See [Impact11.lean](lean/Impact11.lean).

## Why the lower bound grows with c

By [Net11Cover.lean](lean/Net11Cover.lean) all but at most $4c^2k$ vertices x lie on one clique from every class. Fix such an x. Put $h=2(c-B)$. From its defect neighborhood remove the other points of those h cliques. Call what remains L. The cliques only share x and each has at least d other vertices, so

$$|L|+hd\le(2c+1)d+c^2-1.$$

Take exactly $r=c-p$ vertices in $A_x$ and call this set T. There are enough because the degree of x increases by at least r. Put $z=\sum_{y\in T}|G(y)\cap L|$. Every row meets each clique in at most one point. For a new neighbor y, every vertex of $G(y)$ outside the defect neighborhood of x contributes a walk from x. Moreover the r rows have pairwise intersections of size at most one. Therefore

$$rd\le z+rh+\sum_{y\in T}W_G(x,y),\qquad z\le |L|+\binom r2.$$

Combining these inequalities, the walk sum is at least $(c-p-2B-1)d-4c^2$. The gap hypothesis gives $c-p-2B-1\ge(c+1)/2$. The size hypothesis now gives

$$2\sum_{y\in A_x}W_G(x,y)\ \ge\ ck.$$

This is [Mass11.lean](lean/Mass11.lean). It counts all walks, avoiding the loss of a factor of c from treating every destination above a cutoff the same way.

At least $9N/10$ vertices are covered. The [square degree bound](../lean/RegConclusion.lean) allows $M=k+2(c+1)$ even for irregular H, so $10(d+2M)\le31k$. Summing and applying the charging inequality yields $9cN\le62f$, which implies $cN\le7f$. The earlier [threshold argument](lean/Quant11.lean) and [uniform bound](lean/Far11.lean) remain available separately.

## The exact remaining Ramsey question

[Repair11.lean](lean/Repair11.lean) proves both directions of the following criterion.

> The Ramsey savings are unbounded if and only if for every nonnegative p there are arbitrarily large k such that **every** simple four-cycle-free $(k-6p-3)$-regular graph on $k^2$ vertices can be converted into a simple four-cycle-free graph of minimum degree at least $k-p$ by deleting fewer than $(6p+3)k^2/14$ edges and making any number of additions.

The proof of the forward implication uses roots at which the lower-degree graphs do not exist, so that the universal statement holds vacuously. In the other direction, if savings were bounded, the [projection theorem](lean/Net11Equiv.lean) would supply a fixed B and graphs with the required classes at every sufficiently large admissible root. Set $p=B$ and $c=6B+3$. This c is odd, so parity allows every k. The theorem above rules out the claimed conversion at all sufficiently large k.

The unresolved step is proving the conversion property, or otherwise excluding the structured witnesses at appropriately chosen roots. The deletion theorem alone excludes a relation between two graphs. It does not exclude either graph individually.

## Where uniform repair fails

[Counter11.lean](lean/Counter11.lean) rules out automatic repair for every $p\ge5$ at arbitrarily late roots with no prime power from $k-W$ through $k+6p-2$, for any fixed $W$. [Fixed11.lean](lean/Fixed11.lean) gives exponentially many separated examples when the right endpoint is shortened and $p$ is sufficiently large. See [the parameters and proofs](Families.md). The repair criterion above only requires arbitrarily late successes for each p.
