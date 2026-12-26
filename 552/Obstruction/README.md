# Obstruction tests for Erdős 552(ii)

This extends the [regular factor construction](../Erdos-552-Positive-Loss.md). The Ramsey question remains open. The Lean project includes the following results.

* **[Covering up to edge changes](Covering.md).** An exact reformulation of the unrestricted problem asks for a short list approximating only structured graphs. For every parameter choice, arbitrarily large roots violate the desired covering bound even in the indicated gaps between prime powers.
* **[Many separated examples and a counting criterion](Families.md).** For every fixed $c\ge18$ there are arbitrarily large $k$ with at least $k^{k^2}$ loss-$c$ graphs having $2(c-17)$ clique classes. Every pair differs in more than $2k^2$ undirected edges after every relabeling. This holds even with no prime powers in $[k-W,k+c-17]$ for any fixed $W$. The [fixed-loss counting test](lean/Criterion11.lean) is equivalent to unbounded Ramsey savings.
* **[A deletion obstruction proportional to the loss](Robust.md).** Under $4B+2p+3\le c$ and $418c^2\le k$, a loss-c regular graph with $2(c-B)$ specified clique classes in its defect graph must lose at least $ck^2/14$ undirected edges to reach a four-cycle-free graph of minimum degree $k-p$, with unrestricted edge additions. [Repair11.lean](lean/Repair11.lean) gives an equivalent formulation of the open problem.
* **[Examples at consecutive orders](Interval.md)** and **[the longer interval](Layers.md)** use fields of characteristic two. Lean proves both interval theorems given the field, and supplies an infinite tower of actual fields. The longest range reaches $q^2+d-1$ when $q/2<d\le q-2$ and d is even.
* **[Sharp incidence mismatch](Sharp.md)** and the finite multiplicity criterion below restrict how potential witnesses can be built.

**Further written result.** [Counting factors with prescribed walk counts](Counting.md) gives sharper single-parent asymptotics and simultaneous packing across intervals. The [formal counting proof](Families.md) uses elementary deletion and works independently of the permanent argument.

## Sharp incidence mismatch

[Sharp.md](Sharp.md) gives the two-sided result in [Sharp11Pair.lean](lean/Sharp11Pair.lean). The leading constant for uniform lower bounds is one in units of $c^2(k+c+1)$ as the loss grows. The bound applies for every $k\ge512(2c+1)^6$ and all plane orders $q\le(k-c-2)^2$, with explicit accuracy conditions. The matching examples occur at arbitrarily large roots for each sufficiently large loss. The construction in this proof is separate from the longer consecutive-order result.

## A necessary multiplicity of graphs

A graph of loss c here is simple and four-cycle-free, with $k^2$ vertices and degree $k-c$. Admissibility means $k^2(k-c)$ is even. The question asks whether $n+\sqrt n-R(C_4,K_{1,n})$ is unbounded.

**Theorem.** If the savings are bounded, there are constants B and L such that for all nonnegative integers $c,t,m$ and all admissible $k\ge\max(L,\mathrm{limit}(c,t))$ with $2(B+1)m\le c$, there are at least **m pairwise nonisomorphic** graphs of loss c. Here $A=128000(c+1)$ and

$\mathrm{limit}(c,t)=1+418c^2+A^4+(Ac)^2+(At)^2.$

The stronger conclusion in [Family11.lean](lean/Family11.lean) assigns each graph a distinct interval of walk counts. This conclusion, quantified as above, is equivalent to bounded savings. The bound permits c and m to grow with k.

**An equivalent obstruction.** Choose any positive integer function $M(B)$. The savings are unbounded if and only if for each B there are arbitrarily large k at which fewer than $M(B)$ isomorphism classes exist at loss $2(B+1)M(B)+1$. See the multiplicity test in [Family11.lean](lean/Family11.lean). The reverse implication uses the theorem with $m=M(B)$ and $t=0$. The forward implication follows from the previously proved nonexistence of regular hosts on selected blocks. The required upper bound on the number of types is still missing.

### Why the graphs differ

For a vertex x, let $Z_t(x)$ count all y with at most t three-step walks from x, including x if applicable. A defect clique is a set of vertices whose open neighborhoods are pairwise disjoint.

1. [Joint11.lean](lean/Joint11.lean) proves a universal local obstruction. If h defect cliques of size at least $k-c+1$ pass through x and only meet there, then
   $h+Z_t(x)\le 2c+1\qquad(k>3c^2+4c+(2c+2)t).$
   Puncturing these cliques at x removes at least $h(k-c)$ defect neighbors. Each ordinary neighborhood meets each clique in at most one point. The remaining capacity bounds the number of low-count destinations.
2. Under bounded savings, first take a graph of loss b with $2(b-B)$ parallel classes as below. Reduce its degree again to loss c while preserving paths. [Tune11.lean](lean/Tune11.lean) shows that every vertex satisfies $Z_0(x)\ge c-b$. At all but at most $4b^2k$ vertices, and at least a $207/209$ fraction, one has
   $c-b\le Z_0(x)\le Z_t(x)\le c-b+2B+1.$
   The original cliques persist in the final defect graph. This works for each $B<b<c$ with admissible intermediate and final degrees.
3. Take $b_i=2(B+1)(i+1)-1$ for $0\le i<m$. Each $b_i$ is odd and admissible at every k. The indicated intervals for the minimum of $Z_0$ are disjoint. [Iso11.lean](lean/Iso11.lean) proves walk-count preservation under graph isomorphisms. [Profile11.lean](lean/Profile11.lean) and [Multiplicity11.lean](lean/Multiplicity11.lean) separate every pair.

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

ordered entries, including diagonal entries. At $q>k+c$ in this range, the total incidence count is already less than $N(d-1/4)$. At the critical order $q=k+c$, the matching construction shows why allowing deletions makes a difference. No plane embedding is assumed in the walk and cut results.

## Replay

The combined project imports 258 Lean modules and audits 166 declarations in its two entry points. The [GitHub workflow](../../.github/workflows/erdos-552-lean.yml) verifies the input hashes and compares the fresh Linux transcript with the committed replay after the platform line.

The [clean build record](replay.log) ends with a successful fresh kernel replay. From this directory `shasum -a 256 -c SHA256SUMS` checks each input, both module lists, the verification script and the recorded log. The written notes and JavaScript experiments are independent of the Lean build.

From this directory, with the full Lean 4.33.1 toolchain installed, run `sh verify.sh`. It compiles the parent project and the extra modules in a temporary directory, checks both lists of audited declarations and runs `leanchecker --fresh -v Beyond552`. No prebuilt project objects or Mathlib are needed.
