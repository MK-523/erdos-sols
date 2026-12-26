# Counting regular factors with prescribed three-step walk counts

**Status.** Written proof for review. The [Lean family theorem](lean/Family11.lean) separates one graph per interval of walk counts. This note counts graphs *within* each interval and separates them in edit distance across intervals. The enumeration, asymptotic estimates and packing argument on this page have not been formalized in Lean.

Fix integers $B<b<c$ with $c-b=2a>0$, a fixed nonnegative integer t, and $N=k^2$. All logarithms are natural. A type means an isomorphism class. For graphs F and H on N vertices let

$$\rho(F,H)=\min_\pi |E(F)\triangle E(\pi H)|,$$

where edges are unordered and $\pi$ ranges over all permutations.

## Theorem

Let G be any simple four-cycle-free graph on N vertices, regular of degree $k-b$. Assume its defect graph has $2(b-B)$ parallel classes as in [Net11Frame.lean](lean/Net11Frame.lean). Each class contains $k-b$ disjoint cliques of size at least $k-b+1$, and cliques in different classes meet in at most one vertex. No field hypothesis is used.

As k tends to infinity through these inputs, the number T of types of spanning $(k-c)$-regular subgraphs of G satisfying [Profile](lean/Profile11.lean) with parameters $(k,c,B,b,t)$ satisfies

$$\log T = a N\log k+O(N).$$

Specifically, writing $Z_t(x)$ for the number of destinations with at most t three-step walks from x in the output, the graphs retain the cliques of G and satisfy

$$Z_0(x)\ge c-b,\qquad Z_t(x)\le c+b+1$$

everywhere, and $Z_t(x)\le c-b+2B+1$ outside the union of the vertices missing at least one class. That union has size at most $4b^2k$. The lower bound still holds if x itself is omitted from the count.

For every fixed $0\le\alpha<a$, a subfamily of at least

$$\exp((a-\alpha)N\log k-O(N))$$

types has $\rho>2\alpha N$ between distinct members. All implied constants are independent of G. The matching upper bound on T concerns subgraphs of **one prescribed G**. An upper bound across all hosts is a different problem.

## 1. Protect the same edges for every factor

Apply [Scale11.lean](lean/Scale11.lean), theorem parameters_growing, with $c+1$ in place of c. All its hypotheses hold for sufficiently large k. Put $K=2(2r+s)$ for the returned parameters. In particular

$$3b^2+4b+(2b+2)4qs<k,\quad s\ge t+2(c+1),\quad \operatorname{strong\_threshold}(c+1+K)<k.$$

Here the last function is $\max(101C,(8C+1)(10C+1))$ at $C=c+1+K$, so $K=O(\sqrt{k})$.

By [Protect11.lean](lean/Protect11.lean) choose a fixed protected subgraph P with maximum degree at most K. For every nonadjacent ordered pair with at least $4qs$ three-step walks, more than s such walks have their middle edges protected. Their middle edges form a matching between the two endpoint neighborhoods by uniqueness of common neighbors. This also applies to a repeated endpoint under the stated nonadjacency condition.

Every spanning $(k-c)$-regular subgraph H retaining P now has the desired profile. Indeed, for any of the designated nonedges we lose at most $2(c-b)$ of those protected walks to first or last edge deletions. Any surviving adjacent pair has at least $k-c$ walks by backtracking. Thus every destination counted by $Z_t(x)$ was either a deleted neighbor or had at most $4qs$ walks in G. There are $c-b$ deleted neighbors, each with zero remaining walks by four-cycle-freeness. The remaining candidates number at most $2b+1$ everywhere, and at most $2B+1$ at vertices covered by all classes, by the counting arguments in [Joint11.lean](lean/Joint11.lean) and [Tune11.lean](lean/Tune11.lean). The original cliques persist under deletion. These are the implications used after the factor choice in [Hold11.lean](lean/Hold11.lean).

## 2. Count the deletions

Take the even number D among $k-c-K$ and $k-c-K-1$. In $G\setminus P$ we have minimum degree at least $k-b-K\ge D+1$, maximum degree at most $k\le D+C$, and $ND$ even. The theorem regularize in [Prescribe.lean](../lean/Prescribe.lean) supplies a D-regular spanning subgraph R. In particular $D=k-O(\sqrt{k})$.

Orient an Euler tour in each component of R, so every vertex has indegree and outdegree $D/2$. Make a bipartite graph with two copies of the vertex set and edges from the tail copy to the head copy. Successively remove a perfect matching a times. Each gives a directed cycle cover without loops or two-cycles. Hence deleting their underlying edges from G gives one permitted H.

At step i, starting from zero, the graph is bipartite regular of degree $D/2-i$. The [van der Waerden permanent bound](https://csikvarip.web.elte.hu/counting_graphs_book.pdf#page=186) gives at least $N!((D/2-i)/N)^N$ perfect matchings. Equivalently one can use the [regular bipartite matching bound of Schrijver](https://homepages.cwi.nl/~lex/files/countpms2.pdf). For a given deletion set its orientation is fixed, and at each vertex assigning its a outgoing deleted edges to steps has at most $a!$ choices. Thus the number of distinct labeled H is at least

$$\frac{1}{(a!)^N}\prod_{i=0}^{a-1} N!\left(\frac{D/2-i}{N}\right)^N
=\exp(aN\log k-O(N)).$$

Conversely every such H deletes exactly $aN$ edges of G. Choosing that many from at most $Nk/2$ gives the upper bound $\exp(aN\log k+O(N))$.

## 3. Relabeling costs only a subexponential factor

For fixed L, at most $\exp(O(k^{5/3}\log k))$ permutations $\sigma$ satisfy

$$|E(G)\triangle E(\sigma G)|\le LN.$$

Here is a deterministic encoding. Fix $h=\lfloor k^{1/3}\rfloor$ distinct vertices called anchors. Record the images under $\sigma$ of their neighbors, at most hk vertices. Outside the following exceptions each vertex x has a distinct witness for every anchor, namely the unique common neighbor of x and that anchor.

* Exclude the anchors themselves.
* Exclude vertices missing a witness for some anchor. The defect degree is $N-(k-b)(k-b-1)-1=O(k)$, so these cost $O(hk)$.
* A witness used by x for two anchors belongs to their common neighborhood. Each anchor pair has at most one common neighbor, with at most k neighbors x. Exclude all these x at cost $O(h^2k)$.
* Exclude vertices incident to at least $h/3$ edges whose images are absent from G. There are at most $6LN/h$ such vertices, by counting endpoints.

Record all excluded vertices and their images. There are $O(k^{5/3})$ entries, each costing $O(\log k)$ bits. Every remaining image must be adjacent in G to more than $2h/3$ of the h recorded witness images. Two candidates would share more than $h/3$ neighbors, impossible for large k. This proves the encoding bound, whose logarithm is $o(N)$.

For any fixed target F on N vertices the number of permutations with $|E(G)\triangle E(\pi F)|\le LN$ has the same bound. If any such $\pi_0$ exists, apply the preceding argument to $\sigma=\pi\pi_0^{-1}$ with $2L$ by the triangle inequality. In particular for an isomorphism from F onto a factor H above, the distance to G is exactly $aN$. Dividing the labeled count by the resulting upper bound on multiplicity proves the assertion about T.

## 4. Packing within and across intervals

For any target F of degree $k-c$, count the labeled H above with $\rho(F,H)\le 2\alpha N$. An admissible relabeling of F lies within $(2\alpha+a)N$ edges of G, so there are only $\exp(o(N))$ possible permutations. For each one, H deletes at most $\alpha N$ edges from $\pi F$ and adds the same number. There are at most $Nk/2$ candidates for deletion, and only $(2\alpha+a)N$ for addition since H lies in G. The standard binomial estimate gives a ball size at most

$$\exp(\alpha N\log k+O(N)).$$

For $\alpha=0$ the deletion choice is empty. Greedy packing now proves the separation bound.

The same conclusion holds **simultaneously** for a fixed finite set of intermediate losses b at common $B,c,t$, each with an appropriate G, provided $\alpha<\min_b (c-b)/2$. Process the bands in increasing order of $a=(c-b)/2$. In a band with exponent a, every earlier band with exponent $a'<a$ has used at most $\exp((a'-\alpha)N\log k+O(N))$ centers if we stop at the desired lower bound rounded up. By the uniform ball estimate they exclude at most $\exp(a'N\log k+O(N))$ candidates. This is negligible compared to the supply. Apply the greedy argument to the remainder.

## 5. A fixed-loss counting criterion

Write $U(k,c)$ for the number of **all** isomorphism classes of simple four-cycle-free regular graphs of order $k^2$ and degree $k-c$. The following are equivalent.

1. The Ramsey savings are unbounded.
2. For every positive odd c, there are arbitrarily large k with $U(k,c)<k^{ck^2/4}$.
3. The condition in 2 holds for arbitrarily large fixed odd c.

Indeed, unbounded savings give arbitrarily late roots with $U(k,c)=0$ for every fixed odd c by the prescribed block theorem in [Congruence.lean](../lean/Congruence.lean). Conversely, if savings are bounded, take B from [Net11Equiv.lean](lean/Net11Equiv.lean) and fix $b=2B+1$. The requisite G exists for every sufficiently large k, since odd b always gives admissible parity. For each fixed odd $c>2b$ the exponent $a=(c-b)/2$ strictly exceeds $c/4$. Thus the lower bound in this note rules out 3. One may even replace $1/4$ by any fixed positive constant strictly less than $1/2$, by taking c sufficiently large relative to b.

For each fixed large odd c the other allowable odd b give many different groups of examples. Taking $b_i=2(B+1)(i+1)-1<c$ separates their minimum zero counts into disjoint intervals while retaining the exponential estimate for each group.

**Open step.** We do not have the upper bound in 3. The lower estimate uses the existence of a host, and the upper estimate in the theorem counts factors inside a single host. Neither of these controls the total number of hosts. This differs from the earlier growing-loss counting argument for asymmetric graphs on $k^2+k-c$ vertices. Here c is fixed, the order is $k^2$, and the three-step walk counts are prescribed. No claim of priority is made.
