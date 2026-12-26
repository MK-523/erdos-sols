# Obstruction tests for Erdős 552(ii)

This extends the [regular factor construction](../Erdos-552-Positive-Loss.md). The Ramsey question remains open. All bounds here are necessary conditions or equivalent forms of the problem.

## Three-step walks

Take a simple four-cycle-free graph G of degree k−b on k² vertices and a spanning regular subgraph H of degree k−c. Write p=c−b and suppose p<k−c. Denote by T(x) the endpoints, other than x, of the two-step walks in G from x that start with a deleted edge.

**Exact reconstruction.** For every vertex i the score |T(x) ∩ H(i)| is k−c when xi was deleted, and at most p otherwise. Thus H and T together recover G with the original vertex labels. In the first case all of H(i) lies in T(x). In the second, H(i) meets each of the p original neighborhoods used to form T(x) in at most one vertex. See [Net11Decode.lean](lean/Net11Decode.lean).

Write W(x,y) for the number of length-three walks from x to y in H, allowing repeats. Every deleted neighbor y has W(x,y)=0, since a surviving walk would give a four-cycle in G. In particular there are at least p distinct such y other than x.

**Upper bound with no construction hypothesis.** For any simple four-cycle-free H of degree k−c on k² vertices, at most 2c+1 destinations y per x satisfy W(x,y) ≤ t if

$$k>3c^2+4c+(2c+2)t.$$

In fact H(y) contributes at least k−c−t vertices to the defect neighborhood of x. Any two rows H(y) share at most one vertex. Taking 2c+2 rows and subtracting their pairwise overlaps would exceed the defect degree. See [Net11Gap.lean](lean/Net11Gap.lean).

[Net11Ramsey.lean](lean/Net11Ramsey.lean) incorporates both constraints in the restricted Ramsey equivalences. The score gap is required for the same T that satisfies the two intersection bounds. It does not claim every regular graph can be extended.

## Selection lemma

[Select11.lean](lean/Select11.lean) uses conditional expectations with integer weights. With fewer than 2^s tests of size at most k, even q>0 and k≤qr, a single selection meets each designated upper test in fewer than 2r+s items and each designated lower test of size ≥4qs in more than s items. Tests contain no duplicates. This is a tool for preserving paths during degree reduction.

## Preserving walks under degree reduction

Write $A=128000(b+1)$. If $b<c$, $k^2(k-c)$ is even and $k\ge\max(A^4,(Ac)^2,(At)^2)$, [Loss11.lean](lean/Loss11.lean) constructs a spanning regular subgraph H such that at **every** vertex

$c-b\le \#\{y\ne x:W(x,y)=0\}\le\#\{y:W(x,y)\le t\}\le c+b+1.$

For pairs that are nonedges of G, middle edges in the three-step walks form a matching between the endpoint neighborhoods. A sparse set of those middle edges is protected by the selection lemma. The first and last edges then cost at most $2(c-b)$ walks. At most $2b+1$ low-count destinations survive outside the deleted neighbors. See [Hold11.lean](lean/Hold11.lean) and [Scale11.lean](lean/Scale11.lean).

## Large cliques in the defect graph

The defect graph D joins distinct vertices with no common neighbor. Write $d=k-c$. If the Ramsey saving is bounded, [Net11Equiv.lean](lean/Net11Equiv.lean) gives fixed B and L such that for **every** $c>B$ and $k\ge\max(L,418c^2)$ with $k^2d$ even, some regular four-cycle-free graph of degree d on $k^2$ vertices has the following structure.

* D contains $2(c-B)$ classes, each with d disjoint cliques of size at least $d+1$. Cliques in different classes intersect in at most one vertex.
* At most $4c^2 k$ vertices miss any class. At most $(2B+1+1/69)k^3$ ordered edges of D lie outside the cliques.

The first condition also implies bounded saving when quantified this way. Construction uses a larger graph on a shifted square. [Net11Cover.lean](lean/Net11Cover.lean) and [Net11Pack.lean](lean/Net11Pack.lean) prove the two bounds. The class condition alone is possible on arbitrarily late blocks of roots with no nearby prime powers, for suitable fixed losses depending on the block parameters.

## Two further obstructions

**Cuts.** In every such regular four-cycle-free graph on $N=k^2$ vertices with $2\le d<k$, put $r=N-d^2+d-1$. For every two-coloring let q count ordered monochromatic edges of D. [Spec11Main.lean](lean/Spec11Main.lean) proves

$N^4\le 2\cdot10^{15}r q^4.$

For fixed positive c this forces at least a positive constant times $k^{7/4}$ such edges. It does not exclude graphs whose defect graph has many monochromatic edges in every cut.

**Projective planes.** Assume $2048\le c\le k$, $k\ge512(2c+1)^6$. Assign distinct point labels and independently distinct line labels to the vertices in any projective plane of order $q\le(d-2)^2$. [Geom11Universal.lean](lean/Geom11Universal.lean) proves the induced incidence matrix differs from every simple d-regular graph on these vertices in at least

$\frac{(2c+1)^2(k+c+1)}{16}$

ordered entries, including diagonal entries. At $q>k+c$ in this range, the total incidence count is already less than $N(d-1/4)$. Below or at the critical order, unrestricted deletion of incidences remains a separate possibility. No plane embedding is assumed in the walk and cut results.

## Replay

From this directory, with the full Lean 4.33.1 toolchain installed, run `sh verify.sh`. It compiles the parent project and the extra modules in a temporary directory, checks both lists of audited declarations and runs `leanchecker --fresh -v Beyond552`. No prebuilt project objects or Mathlib are needed.

