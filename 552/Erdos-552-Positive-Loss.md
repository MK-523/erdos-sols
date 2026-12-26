# Erdős 552(ii) · A regular factor with controlled common neighbors

**25 December 2026 · Research note and Lean proof guide**

**Status.** We prove a structural theorem for every regular four-cycle-free graph in a range relevant to Erdős 552. We use it to give a stronger equivalent test for unbounded Ramsey savings. We also construct arbitrarily late blocks on which this test fails to exclude the graphs, even inside gaps between prime powers. The unrestricted conjecture remains unresolved. This note gives the mathematical argument and a guide to the accompanying formal proof.

## 1. Main theorem

Let $G$ be a simple $g$-regular graph without a four-cycle on $N=k^2$ vertices. Set

$$
g=k-b,\qquad d=k-c,\qquad p=c-b,\qquad r=p(g-1).
$$

For any graph $F$ here, its **defect graph** $D_F$ joins distinct vertices with no common neighbor in $F$. A four-cycle with chords still counts. Thus any two different vertices have at most one common neighbor in $G$, and the same holds in every subgraph. We use $F(x)$ for a neighborhood and $A_F$ for an adjacency matrix.

Take nonnegative integers $b,m$. Use the following explicit sufficient bounds, with $A_b$ specified below.

$$
c\ \ge A_b(m+1)^4,\qquad k\ \ge 418c^2,\qquad k^2d\ \text{even}.
$$

**Theorem.** There is a spanning $d$-regular subgraph $H\subseteq G$ with all the properties below simultaneously. Write $P=G\setminus H$ for the $p$-regular graph of deleted edges. Define $x\to z$ when $x\ne z$ and a two-edge walk $x,i,z$ in $G$ starts with an edge of $P$. Let $T(x)$ be the set of these targets.

1. $T$ is contained in $D_H$. Every vertex has $r$ incoming and $r$ outgoing arcs. Of the latter, exactly $p(p-1)$ are reciprocal and $pd$ are one-way.
2. Put $\eta=1/(25(m+1))$. For **every** $x\ne y$, let $h_{xy}=|T(x)\cap T(y)|$. The complete set of simultaneous estimates is

$$
\begin{array}{ll}
 (1-\eta)c^2\le h_{xy}\le p^2 &
       \text{if the pair is not reciprocal},\\[2mm]
 (1-\eta)c^2\le h_{xy}-(g-2)\le(p-1)^2 &
       \text{if the pair is reciprocal}.
\end{array}
$$

3. For every vertex $x$ and **every** subset $Y$ of at most $c$ vertices, the number of ordered $D_G$-incidences from $P(x)$ into $Y$ is at most $3c^2/(100(m+1))$. The subset can be chosen after seeing $H$.
4. The defect graph $D_H$ has degree $\delta=N-d^2+d-1$, diameter two and vertex connectivity $\delta$. Every minimum vertex cut is the full open neighborhood of a vertex. On every integer vector $f$ with coordinate sum zero,

$$
|f^{\mathsf T} A_{D_H} f|\ \le (4b+7)k\,\|f\|_2^2 .
$$

5. The directed relation determines the collection of neighborhoods of $P$ as unlabeled sets. For a reciprocal pair $x,y$, take every $z$ such that $|T(x)\cap T(y)\cap T(z)|>p^2$. The resulting set is exactly $P(i)$, where $i$ is the unique common deleted neighbor of $x,y$. It has $p$ vertices, and all its distinct pairs are reciprocal. Every neighborhood of $P$ occurs this way. Moreover $G(i)\subseteq\{x,y\}\cup(T(x)\cap T(y))$, with at most $(p-1)^2$ extra vertices in the displayed set.

**Scale.** The parameter $m=3$ gives 99% in both intervals, after subtracting the specified contribution for reciprocal pairs. The sufficient constants are very large. For example, if $b=1$, the simplified lower bound on $c$ at $m=3$ is $13\,421\,772\,800\,001\,547\,034\,624$. This is a structural result about large graphs. It gives no new small Ramsey value.

**Exact thresholds.** For $s=100(m+1)$ and $q=1000s$, define

$$
U=65536q^2(b+1)^2+3s,\qquad
B(b,m)=4b+2000+s(2b+209+2s)+2s^2U.
$$

Set $A_b=B(b,0)$. The arithmetic lemmas give $B(b,m)\le A_b(m+1)^4$ and $\mathrm{limit}(m,c)\le418c^2$ when $c\ge B(b,m)$. The proof works with these sharper internal thresholds as well. See `BlockThreshold.lean`, `GrowthStart.lean`, `GrowthLimit.lean` and `E552.Network.full_factor` in `Synthesis.lean`.

## 2. Proof of the construction

### Choosing enough deleted edges

The hard part is selecting many deletions at each vertex without overwhelming other vertices, while keeping all intersections under control. Set $\Delta=N-g^2+g-1$ and $w(i,j)=|D_G(i)\cap D_G(j)|$. For every $x$ we have

$$
\sum_{i,j\in G(x)} w(i,j)\le \Delta(\Delta+g-1)\le 16(b+1)^2g^2.
$$

To see the first bound, use $D=A_{D_G}=J+(g-1)I-A_G^2$, where $J$ is the all-ones matrix. Regularity gives $DA_G=A_GD$. The sum is $(A_GD^2A_G)_{xx}=\Delta^2+(g-1)\Delta-(D^3)_{xx}$. The proof in `DiamMoment.lean` does the double count directly.

Take $\ell=\lfloor(c-b-201)/(s+1)\rfloor$ and $t=s\ell$. We select $s$ new neighbors of each vertex in each of $\ell$ rounds. Write $X_x$ for its accumulated choices. The selection lemma produces an undirected graph $P_0\subseteq G$ such that $X_x\subseteq P_0(x)$, $|X_x|=t$, $\deg_{P_0}(x)\le(s+1)\ell$, and

$$
\sum_{\substack{i,j\in X_x\\ i\ne j}}\min(c,w(i,j))\ \le U t^2. \tag{1}
$$

Here are the main steps of `FastBlock.select_many`.

- Reject repeats, entries $i$ for which $\sum_{j\in G(x)}w(i,j)$ is above $1024q(b+1)^2g$, and entries whose overlap sum against the previous choices is above $65536q^2(b+1)^2\max(1,|X_x|)$. The moment bound and the first test on all earlier choices give at least $g-g/(8q)$ eligible entries per row by counting. The second test controls interactions between rounds. Within a round the cap $c$ costs at most $sct$ over all rounds, at most $3st^2$ since $c\le3t$.
- Take a maximal undirected set of mutually eligible edges with degree at most $s$. If $h$ vertices remain unsaturated and $B_0$ counts ordered $G$-edges between them, maximality gives $B_0\le h(s+2g/(8q))$. Counting their incidences outside this set and using common-neighbor uniqueness gives $hg^2+h^2\le N(h+g)+2B_0g$. The thresholds imply $100sh\le N$.
- Match the missing choices of the unsaturated vertices to distinct eligible targets. The expansion bound for a set of $a$ rows, each with at least $e$ available neighbors, is $ae^2/(a+e)$. It follows by Cauchy–Schwarz since each pair of rows shares at most one neighbor. Applied to the sets of deficient rows this verifies Hall's condition for the missing slots. Each vertex receives at most one extra edge as a target. The undirected degree cost is at most $s+1$ per round.

The prescription theorem now builds an intermediate regular subgraph $R$ of degree $d+200$ that avoids $P_0$. The one unit of slack in $b+(s+1)\ell+1\le c-200$ allows the forced omissions. The final step removes exactly 200 more edges at each vertex while arranging the cut property in Section 3. Thus every $X_x$ is still contained in $P(x)$.

### From (1) to uniform sparsity and the two intervals

Fix $x$, put $X=X_x$ and take any $Y$ of size at most $c$. For $v\in Y$ let $a_v=|D_G(v)\cap X|$ and $E=\sum_{v\in Y}a_v$. In $\sum_{v\in Y}a_v^2$, equal choices of the two elements of $X$ contribute $E$. Each distinct ordered pair contributes at most its capped overlap from (1). Therefore

$$
E^2\le |Y|(E+Ut^2).
$$

This is `Block.capped_cauchy`. It yields $sE\le c^2$. Indeed, for $E\le2c$ use $2s\le c$, and otherwise $E^2\le2Uc^3$ and $2s^2U\le c$. The rounding in $\ell$ gives $s(c-t)\le2c$. The remaining vertices of $P(x)$ contribute at most $(c-t)c$ incidences. Thus

$$
s\,e_{D_G}(P(x),Y)\le 3c^2. \tag{2}
$$

The count is ordered, so overlapping sets pose no problem. The quantifier over $Y$ follows from a deterministic estimate. There is no union bound over all subsets. See `NetworkSparse.lean`.

To see why two intervals arise, use $P$ and $T$ also for their matrices. Uniqueness of common neighbors gives $T=P A_G-pI$. Off the diagonal the entries of $P^2$ equal one precisely on reciprocal pairs. On a pair $x\ne y$ put $e_{xy}=e_{D_G}(P(x),P(y))$ and use $t_{xy}\in\{0,1\}$ for an arc indicator. Multiplying out $TT^{\mathsf T}$ gives the exact identity

$$
h_{xy}+p(t_{xy}+t_{yx})+e_{xy}
=p^2+(g-1)t_{xy}t_{yx}. \tag{3}
$$

The formal proof `Network.exact_overlap` counts two-step walks and removes returns to either endpoint. In particular, when neither direction occurs $h_{xy}=p^2-e_{xy}$. For a one-way pair it is $p^2-p-e_{xy}$. On a reciprocal pair it is $g-2+(p-1)^2-e_{xy}$. The extra $g-2$ targets are the neighbors of the common deleted neighbor other than the endpoints.

Write $v_{xy}=h_{xy}-(g-2)t_{xy}t_{yx}$. We have $c^2-v_{xy}\le (2b+2)c+e_{xy}$. The threshold gives $s(2b+2)\le c$, so (2) yields $s(c^2-v_{xy})\le4c^2$, as required. This is `Network.precise`. A second, direct proof of the weaker lower bound $mc^2/(m+1)$ is included in `NetworkBands.lean`. It counts routes between deleted neighborhoods, with the extra $g-2$ targets accounted for separately.

### Sharpness, recognition and mixing

For any directed relation of these in- and out-degrees, double counting gives, for every fixed $x$,

$$
\sum_{y\ne x}h_{xy}=r(r-1)\le (N-1)c^2.
$$

Some $y$ in each row has $h_{xy}\le c^2$. The factor theorem makes the minimum at least $(1-\eta)c^2$. This proves sharpness of the leading coefficient on this scale as $m$ grows along admissible examples. The assertion concerns $T$. The entire defect graph has a different row size. See `Network.mean_row` and `Design.row_optimal`.

Here is the reconstruction argument. Take a nonempty set $C$ of rows. If $i$ belongs to every $P(x)$ for $x\in C$, the common targets include $G(i)\setminus C$. Otherwise fix $x\in C$. For each $i\in P(x)$ choose $y\in C$ with $i\notin P(y)$. At most $p$ elements of $G(i)$ can occur in $T(y)$, since each of the $p$ intermediate vertices from $P(y)$ shares at most one neighbor with $i$. These $p$ sets $G(i)$ cover $T(x)$, so at most $p^2$ common targets remain. The test is exact when $p^2+|C|<g$. In particular $g\ge p^2+4$ suffices for triples. Distinct reciprocal endpoints determine a unique $i$ and the test recovers exactly $P(i)$. This argument leaves the label of the center and the full graph $G$ undetermined. See `NetworkTriple.lean`.

From $x$, select a uniformly random outgoing target, then a uniformly random incoming predecessor of that target. The transition matrix is $K=TT^{\mathsf T}/r^2$. Since $r\le kc$ and the diagonal entries are $1/r$, every entry of $K$ is at least $(1-\eta)/N$. It is doubly stochastic. Iterating gives

$$
K^j(x,y)\ge (1-\eta^j)/N,\qquad
\frac12\sum_y|K^j(x,y)-1/N|\le\eta^j .
$$

`Network.mix_steps` verifies the integer walk counts after clearing denominators. Apply it with the accuracy index $25m+24$. Separately, `Network.spectral` proves for zero-sum integer $f$ that
$\|Tf\|_2^2\le2p^2(N-g^2+2(g-1)+1)\|f\|_2^2$.

## 3. Ensuring the cut and quadratic-form bounds

Let $F$ be a regular subgraph of $G$ of degree at most $d+200$, let $p_0=g-\deg F$, and suppose a cut of size $h$ separates $A$ from $B$ in $D_F$. Write $a=|A|\le |B|$ and $u=|(G\setminus F)(A)|$, where the last set consists of all neighbors by omitted edges. Its neighbors in $G$ avoid $B$ since any such two-edge path is unique and its first edge is omitted. Regularity and the expansion estimate give

$$
u\ge a,\qquad ap_0^2\le u(a+p_0),\qquad ug^2\le(a+h)(u+g).
$$

With $h\le(2c+600)k$ the numerical bounds imply $a\le2$ (`Thin.two_layers` and `Super.few`). This leaves a possible two-vertex side to eliminate.

In the intermediate graph $R$, call $x,y$ a candidate pair if some set $B$ is separated from the pair in $D_R$ and $|B|+d+1\ge d^2$. Two candidates with the same first vertex and different partners would give, by intersecting their large sets, a three-vertex side with a cut below the preceding bound. Thus the candidate pairs form a matching. For each oriented candidate pair the construction chooses two walks $x,u,z,v,y$ in $R$ with different centers $z$. It requires deletion of $xu$ and retention of $yv,vz$. The first condition makes $z$ a defect neighbor of $x$, while the retained path makes it a nonneighbor of $y$ in the defect graph.

`PosChoice.lean` and `PosTwice.lean` select the paths simultaneously by counting independent transversals, controlling conflicts and vertex loads. There are at most 386 required and 130 forbidden incident edges per vertex. The prescribed-factor lemma realizes the requests while reducing the intermediate degree by 200. The two distinct centers exclude a two-vertex side of a cut of size at most $\delta$. A singleton side costs at least $\delta$ and equality forces exactly its neighborhood to be removed. Conversely removing that neighborhood isolates the vertex, and $d\ge2$ leaves other vertices. Positive common-target counts give diameter at most two, and $d\ge2$ ensures the defect graph is incomplete.

For the quadratic form, $A_{D_H}=J+(d-1)I-A_H^2$. On the zero-sum subspace the same identity for $G$ and regularity of $D_G$ imply $\|A_G f\|_2^2\le(N-g^2+2(g-1))\|f\|_2^2$. Use $A_H=A_G-P$, $\|Pf\|_2\le p\|f\|_2$ and $k\ge c^2$ to obtain the stated bound. Its coefficient uses the original loss $b$. The formal statement `PosSpec.thin_flat` quantifies over integer vectors.

## 4. What this proves about the unrestricted question

Write $R(n)=R(C_4,K_{1,n})$, with $n$ leaves. Denote the assertion that $n+\sqrt n-R(n)$ is unbounded above by $\mathcal U$. The corresponding Lean proposition `UnboundedSaving` says that for all natural $a,L$ there exist $n,r$ with $r\ge L,a$, $r^2\le n<(r+1)^2$, and every two-coloring on $n+(r-a)$ vertices has a red four-cycle or a blue star with $n$ leaves. The floor changes the saving by less than one. Arbitrarily large roots ensure infinitely many $n$. This explains the conventional real-valued phrasing. The formal development uses integer inequalities from the start.

Write $\mathcal H(k,c,m,b)$ for `E552.Design.Host`. It asks for a simple four-cycle-free $(k-c)$-regular graph $H$ of degree at least two on $k^2$ vertices satisfying the cut and quadratic-form bounds, with a directed relation $T$ inside $D_H$. The relation has the specified row and column sizes, number of reciprocal arcs, exact row sum of intersections, both intervals and the triple test giving a reciprocal clique of size $p$ for each reciprocal pair. The predicate also records the implied weaker common-neighbor lower bounds $mc^2/(m+1)$. It does not ask for the input graph $G$ or an assignment of centers to the recovered sets.

**Uniform equivalence** (`E552.Design.bounded_iff_uniform`). We have $\neg\mathcal U$ if and only if there are fixed $b,L$ for which $\mathcal H(k,c,m,b)$ holds for every $m,c,k$ satisfying
$$
A_b(m+1)^4\le c,\qquad k\ge\max(L,418c^2),\qquad k^2(k-c)\ \text{even}.
$$

Indeed, the square and regularization reduction `Reg.all_admissible` gives, under bounded savings, a fixed odd $b$ and regular input graphs for every sufficiently large $k$. Apply the construction. In the reverse direction fix $m=1$ and forget the extra structure. Every sufficiently large fixed loss then has regular witnesses for all sufficiently large parity-admissible roots, which is the same reduction in reverse.

**An equivalent nonexistence test** (`E552.Design.iff_blocks`). Choose arbitrary functions $Q,W,J$ from the natural numbers to themselves. For each $a$ put $u=Q(a)$, $w=W(a)$, $j=J(a)$, and

$$
b=2a+1,\quad m=u+1,\quad c=2\big(B(b,m)+u(4b+7)\big)+1,\quad M=((2w+j+2)!)^2 .
$$

Then $\mathcal U$ holds if and only if, for every $a,L$, some $k\ge\max(L,c+1)$ satisfies all three conditions.

1. $k\equiv w+2\pmod M$.
2. No integer in $[k-w,k+j+w]$ is a prime power.
3. For every $0\le i\le j$ the proposition $\mathcal H(k+i,c,m,b)$ is false.

For the forward implication, the earlier neighborhood-deletion argument transfers large savings to consecutive exclusions for regular graphs at any fixed odd loss and in any prescribed residue class (`Reg.prescribed_block`). In the displayed class each integer in the interval has form $Mv+h$ with $2\le h\le2w+j+2$ and $v>0$ for sufficiently late roots. Since $h^2$ divides $M$, this number has two coprime factors greater than one. For the reverse implication, bounded savings would give a fixed $a$ and degree $k-(2a+1)$ input graphs for every sufficiently large $k$. Apply the construction at that $a$ and use $i=0$ to contradict the third condition. Both losses are odd, making parity automatic.

### Why the arithmetic by itself cannot finish the argument

**Unconditional positive examples** (`E552.Design.positive_blocks`). Fix any $w,j,u,M,z$ with $0\le z<M$ and choose $a$ with $2a\ge j+w+2M+2$. With $b,m,c$ as above, arbitrarily large $k\equiv z\bmod M$ have a prime-power-free interval $[k-w,k+j+w]$ and satisfy $\mathcal H(k+i,c,m,b)$ for **all** $0\le i\le j$. In particular one can take exactly the factorial modulus and residue above for fixed $w,j$.

To construct these roots use `Gap.exact_interval` with width $2w+j+2M$. It provides arbitrarily large $v$ with a prime-power-free interval of that width ending at $v$, followed by a power of two. For each root $K$ in that interval it supplies a graph witnessing $R(K^2)>K^2+K-(v-K)$. Choose $k$ in $[v-(j+w+2M),v-(j+w)]$ with the required residue. For $K=k+i$, shrink the graph to $K^2$ vertices, losing at most two in minimum degree. Since $v-K+2<b$, the regularization theorem yields a $(K-b)$-regular subgraph. Apply the factor construction to every root in the block.

The positive and negative statements may concern different roots. Even fixing the congruence and excluding all nearby prime powers leaves arbitrarily late examples with the entire structure. A proof of unbounded savings still needs an obstruction forcing the third condition somewhere for every $a$ and every lower bound. Conversely, producing a fixed odd loss and regular witnesses for all sufficiently large roots would disprove unbounded savings. Neither step has been established.

## 5. Prior work and scope of the novelty claim

The [problem index](https://aixiv.online/problems/erdos-552) records the question and recent work. The [square reduction](https://aixiv.online/abs/2612.01553) and [regular-factor reduction](https://aixiv.online/abs/2612.01475) by Yi Yu predate this note. Deficiency graphs joining vertices with no common neighbor occur, for example, in [the work on the 227-leaf case](https://aixiv.online/abs/2612.01379). Standard counting, regularization as a general strategy, and the elementary mixing implication are not priority claims here.

The strongest **candidate contribution** is the joint spanning-factor theorem, especially the uniform bound (2) against an arbitrary small set and the resulting two intervals at every pair, while also controlling minimum cuts and the quadratic form. The reconstruction and the equivalent restricted obstruction give additional precise statements to compare. Searches of the problem index, preprint abstracts, arXiv full-text search and web results for regular factors, deficiency or defect graphs, common-neighbor bounds and connectivity did not identify this combination. Terminology varies across extremal graph theory, configurations and designs. Some comparisons were limited to indexed records or abstracts. The search leaves priority unconfirmed. The results still need mathematical review.

The earlier five-value audit remains separate from this development.

| Leaves | Value | Assessment from the earlier certificate and literature comparison |
|---:|---:|---|
| 83 | 93 | Prior result and isomorphic witness in the [December project](https://github.com/lnv-louis/math/pull/98) |
| 98 | 109 | Prior result and isomorphic witness in [Doehl's project](https://github.com/JuliBD/erdos-552-rc4-s98) |
| 102 | 113 | Earlier [102/103 result](https://github.com/zach7036/ramsey-c4-stars-102-103) and an isomorphic December witness |
| 582 | 607 | Candidate new lower witness giving equality with a known upper bound |
| 584 | 609 | Second consequence of the same candidate construction |

The present bundle checks the structural argument. The older finite certificates and graph isomorphisms belong to the earlier separate project. No additional exact value is claimed in this note.

## 6. Verification map

The companion archive includes 136 Lean source modules, a reproducible script and its successful replay log. The top-level module `Positive552.lean` explicitly audits 55 named results. The source uses Lean 4.33.1 and its standard library. Lean checks the integer graph propositions. The discussion of prior work, the interpretation of probabilities, real-number rounding and novelty judgments are prose.

| Question | Entry point in namespace `E552` |
|---|---|
| What does a two-coloring force? | `Ramsey.lean`, `Unrestricted.UnboundedSaving` |
| How are the square and regular cases connected? | `Unrestricted.unrestricted_iff_squares`, `Reg.all_admissible` |
| Where is the main simultaneous theorem? | `Network.full_factor` in `Synthesis.lean` |
| Where is the selection made? | `FastBlock.select_many`, `Block.pin`, `Super.finish` |
| Which identities and estimates control all pairs? | `Network.sparse_bound`, `Network.exact_overlap`, `Network.precise` |
| Can the deleted neighborhoods be recovered? | `Network.large_common_iff`, `Network.recover_pair`, `Network.recover_row` |
| What is the walk estimate? | `Network.mix_steps` |
| Which theorems reach the unrestricted Ramsey statement? | `Design.bounded_iff_uniform`, `Design.iff_blocks` |
| Where do the counterexamples to the gap-only approach occur? | `Design.positive_blocks`, `Gap.exact_interval` |

From the extracted directory run `python3 integrity.py` for the manifest and proof-log check and `sh verify.sh` for a fresh build and kernel replay. The latter ends with `PASS Positive552`. Only `propext`, `Classical.choice` and `Quot.sound` occur in the audited dependencies. The top-level file audits equivalences and supporting results. Neither direction of the open question is settled.

