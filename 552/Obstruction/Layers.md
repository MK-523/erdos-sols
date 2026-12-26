# A longer interval from a decomposition into perfect matchings

[Layers11Interval.lean](lean/Layers11Interval.lean) proves the full interval for enumerated fields of characteristic two. [Layers11Ramsey.lean](lean/Layers11Ramsey.lean) proves regularity, four-cycle-freeness, and the implication for two-colorings. The self-contained Lean construction of fields supplies $2^{2^r}$, and the usual existence theorem for fields of all orders $2^s$ gives the numerical statement for every power of two. The [finite checker](check-layers.mjs) tests separate explicit instances. No priority claim is made.

## Statement

Suppose q is a power of two, d is even and $4\le d\le q-2$. A simple d-regular four-cycle-free graph exists at every integer order N in the following ranges.

| Degree | Minimum N | Maximum N |
| --- | ---: | ---: |
| $d>q/2$ | $(q-1)(d+1)$ | $q^2+d-1$ |
| $d\le q/2$ | $(q-1)(d+1)$ | $2d(q-1)$ |

Write $R(n)=R(C_4,K_{1,n})$ with n leaves. At each such order this gives $R(N-d)\ge N+1$.

## Starting graph and available matchings

Use the ambient graph and starting graph in [Interval.md](Interval.md). Recall that the starting graph has the affine vertices $(u,b)$ with $u\ne0$ and $b\in A$, and all $q-1$ vertices $I_u$. Here A is a set of d elements different from 0 and 1, closed under the fixed-point-free involution $V(b)=b/(b+1)$. Affine adjacency is given by $b+h=uv$ and $I_u$ meets the vertices of first coordinate u. All subsequent graphs are subgraphs of this four-cycle-free ambient graph.

Decompose the edges of the complete graph on A into $d-1$ perfect matchings, with the V-pairs as matching zero. For completeness, identify A with the symbols $\infty$ and $\mathbb Z/(d-1)$. Matching i contains $\{\infty,i\}$ and $\{i-j,i+j\}$ for $1\le j\le (d-2)/2$. Each finite pair has a unique midpoint since $d-1$ is odd. Relabel to make matching zero the desired pairing.

Each round of label pairs lifts to a perfect matching of the original affine vertices. For label pair $\{b,h\}$ the edges in this matching are

$$(u,b)\sim((b+h)/u,h),\qquad u\ne0.$$

The lifted matchings are disjoint since their label pairs are disjoint as sets of edges.

## Keeping all old degrees fixed

Put $r=q-d$ and $L=\min(r,d-1)$. We can add $h(q-1)+j$ vertices for any $0\le h\le L-1$ and $0\le j\le q-1$.

1. For the partial set of j vertices, add $(t,0)$ with t in an inversion-closed set of size j. Perform the exchange using V in [Interval.md](Interval.md). Only edges from matching zero can be deleted.
2. Choose h distinct nonzero labels outside A. This is possible since $h\le r-1$. For each chosen label a insert **all** vertices $(t,a)$ with $t\ne0$. Attach each to its d neighbors $((a+b)/t,b)$ with $b\in A$. For each b, the map $t\mapsto(a+b)/t$ permutes the nonzero field elements. Hence every original affine vertex gains exactly one neighbor per new label. For label number i, $1\le i\le h$, remove the entire lifted matching i. Each original affine vertex loses exactly one neighbor. The new vertices have degree d and the extra vertices $I_u$ are unaffected.

Only the indicated new edges are included. The operations cost no edges twice. The possible increments fill $[0,L(q-1)]$. If $d\le q/2$, then $L=d-1$, giving the second row.

If $d>q/2$, then $r\le d-2$ and $L=r$. There remains a spare matching, number $d-2$, since $h\le r-1\le d-3$. Use its label pairs to add the d vertices $(0,b)$ by the second exchange in [Interval.md](Interval.md) whenever desired. This shifts the same interval by d. The intervals overlap since $d\le q-2$. The largest order is

$$(q-1)(d+1)+(q-d)(q-1)+d=q^2+d-1.$$

This proves the table. The full sets of new vertices do not need any compatibility with V, the label matching, or a subfield.

## Consequence at square orders

For $1\le c<q/4$, put $k=q-c$ and $d=q-2c$. Then $d>q/2$ and the first row applies both at $N=k^2$ and at $N=k^2+d$. In fact the first order exceeds the lower endpoint by $(c-1)^2$, and $k^2\le q^2-1$. In particular the construction at the square star parameter now allows losses growing linearly with q. The Lean theorem **twoFifths** gives the stronger sufficient conditions $2c+4\le q$ and $5c\le 2q$ with $c\ge1$. For the second row of the table one needs $c^2+3d\le qd$. This follows from $c\le 2d$, $3\le d$ and $q=2c+d$. In either case these are selected roots associated with field orders.

## Finite checks

Run `node check-layers.mjs`. For q equal to 8 and 16 the implementation verifies every permitted pair (d,N). It samples larger parameters, including boundaries and the transitions between full and partial sets of new vertices. All 771 generated graphs passed direct checks of degree, symmetry, simplicity, and uniqueness of every common neighbor for distinct vertices.

| q | Cases | Above the previous interval | Largest N |
| ---: | ---: | ---: | ---: |
| 8 | 43 | 17 | 69 |
| 16 | 447 | 297 | 269 |
| 32 | 226 | 145 | 1053 |
| 64 | 55 | 39 | 4157 |
