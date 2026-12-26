# Covering structured graphs up to edge changes

[Compress11.lean](lean/Compress11.lean) proves two statements about the unrestricted question. The first is an equivalence. The second establishes a limitation on how one can prove the condition in that equivalence.

## The graph class

Take integers $B\ge5$, $a\ge1$, $p\ge0$, and odd $c$ with

$$D=B+4a+8,\qquad 4D+2p+3\le c.$$

At a root $k$ set $N=k^2$ and $d=k-c$. We consider simple four-cycle-free $d$-regular graphs on $N$ vertices with $2(c-D)$ classes of cliques in the defect graph. Two distinct vertices are joined in the defect graph if they have no common neighbor. Each class has $d$ disjoint cliques of at least $d+1$ vertices. Cliques from different classes intersect in at most one vertex.

In addition, we require that reaching **any** four-cycle-free graph of minimum degree at least $k-p$ on these vertices costs at least $cN/14$ undirected edge deletions. Arbitrary additions are allowed. This additional property follows from the other conditions when $418c^2\le k$ by [the deletion theorem](Robust.md).

A list of centers **covers** the class if for each graph in the class some center, after a suitable relabeling, can be reached by deleting at most $aN$ edges and adding at most $aN$ edges. Centers can be any simple graphs, including ones with four-cycles or different degrees. Each graph may use its own permutation. Call such a list *short* if its length is strictly less than $k^{aN}$.

## Exact criterion

**Theorem [E552.Ball.compression](lean/Compress11.lean).** The savings $n+\sqrt n-R(C_4,K_{1,n})$ are unbounded if and only if

> for every $B\ge5$ one can fix $a,p,c$ as above so that **arbitrarily large** $k$ have a short covering list.

Both the odd loss and the error radius coefficient must be fixed before selecting the arbitrarily large roots.

If the savings are unbounded, for each fixed odd loss some arbitrarily large roots have no such regular graphs at all. The empty list works. For the reverse implication, assume bounded savings. The regular reduction supplies a constant $A$ and regular graphs of loss $2A+3$ on all sufficiently large square orders. Choose $B=2A+6$ and suppose we have the asserted $a,p,c$.

Put $b=c-4a-8$. This is odd and larger than $B$. Start with the graph at the shifted root $k+(b-B)$. [Projection](lean/Net11Frame.lean) yields a loss-$b$ parent with $2(b-B)$ classes at $k$. By the [covering estimate](lean/NetBound11.lean), with $m=2a+3$, the degree-$d$ factors of the parent satisfying the prescribed walk bounds require at least $k^{aN}$ centers even after allowing the stated deletions, additions and relabelings. They belong to the target class by [trimming the lines](lean/Trim11.lean) and applying the deletion theorem. This excludes a short list at every sufficiently large $k$, a contradiction.

## A limitation on every choice of the parameters

**Theorem [E552.Ball.obstruction_windows](lean/Compress11.lean).** For *every* allowed $B,a,p,c$ and every $W\ge0$, arbitrarily large roots $k$ satisfy both

$$\text{no prime power belongs to }[k-W,k+c-D],$$

$$\text{every covering list has at least }k^{aN}\text{ centers}.$$

Indeed, choose a field order $q=2^{2^r}$ immediately after a sufficiently long gap in the prime powers. Set $k=q-(b-B)-1$. The loss-one graph at $q-1$ projects down to the required parent at $k$. The same covering estimate now applies unconditionally, and the indicated interval ends at $q-1$.

As a concrete choice take $B=5$, $a=p=1$ and $c=73$. The graph class has $112$ classes of cliques. Arbitrarily late roots have no prime power through $k+56$ in the indicated interval, and even $k^{k^2}-1$ centers do not cover those graphs with $k^2$ changes allowed in each direction.

The two theorems are compatible. The second supplies arbitrarily late failures while the first asks for arbitrarily late successes. A proof using this approach would have to find appropriate roots or else establish eventual failure for all choices at some common $B$. Neither is established here.
