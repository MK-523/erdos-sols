# Counting possible differences at both endpoints

Let $a_1<\cdots<a_k$ be positive integers at most $n$, and write $S_0=0$ and $S_i=\sum_{s=1}^i a_s$. A valid list has pairwise distinct $S_j-S_i$ over $0\le i<j\le k$. Let $V(n)$ include all valid lists, including the empty one.

A menu at position $i$ is a finite set $M_i$ of candidate values for $S_i$. A tuple covers a list when $S_i\in M_i$ for every $i$. Write $m_i=|M_i|$ and $w_i=2m_i-1$.

## Theorem 1

For $1\le k\le n$ there is a family of $\exp(o(n))$ tuples covering all valid lists of length $k$. All error estimates are uniform in $k$. The menus have size $O(\log^6(2n))$. The following hold simultaneously.

1. Within each tuple let $D_{ij}=M_j-M_i$ for $0\le i<j\le k$, and let $c_z$ count the **index pairs** with $z\in D_{ij}$. Then
   $$
   \sum_z c_z(c_z-1)=o(n^2). \tag{1}
   $$
2. Fix a positive integer $R$, set $x_j=j/R$, and prescribe the number of terms in each bin $(x_{j-1}n,x_j n]$. Do this separately for each possible vector of bin sizes, retaining only tuples which cover at least one valid list with those sizes. In each bin remove the first and last $\lceil\rho n\rceil$ term positions for a fixed $\rho>0$, or the entire bin if shorter. Denote the retained positions by $I$ and the bin at position $i$ by $j(i)$. Then
   $$
   \boxed{\sum_{i\in I}\frac{2m_i-1}{x_{j(i)}}\le (1+o(1))n.}\tag{2}
   $$
   Removing additional positions is allowed. The $o(1)$ depends on $R,\rho$. The number of bin vectors is at most $(n+1)^R$.

The old single-endpoint estimate used $m_i$ in place of $2m_i-1$. This strengthening is useful even for two choices per position, where the cost rises from two to three. The proof uses the general strategy of [hypergraph containers](https://arxiv.org/abs/1204.6595). The specific reduction and all the needed container estimates are proved below.

## 1. Small initial menus

Set $L=\lceil\log^2(2n)\rceil$. Divide the terms into consecutive chunks of length $L$, allowing a shorter final chunk. Record all boundary indices and their prefix marks. Call a chunk bad when the difference between its last and first term exceeds $L^2$. The sum of the differences over all chunks is at most $n$, so at most $n/L^2$ chunks are bad. Record all their individual marks and indicate the bad chunks. 

These data use $O(n/L+1)$ integers of size $O(n^2)$, hence $o(n)$ bits. In a good chunk of length at most $L$ its mark differs from the linear interpolation of the endpoints by at most $L^3$. At each position not recorded exactly use the integers within $L^3$ of the interpolant. At exact positions, including zero, use a singleton. Every candidate $x$ at position $i$ thus satisfies
$$
 |x-S_i|\le U:=2L^3.
$$
Record the first $\min(k,4U)$ marks as well. This adds $O(U\log(2n))=o(n)$ bits. The resulting initial menus $C_i$ are strictly ordered and disjoint, since for $i>4U$ the gap $a_i\ge i>4U$. Their sizes are polylogarithmic. Discard data with no valid realization. For each remaining data set fix one valid realization to justify estimates. The algorithm does not need to know this witness.

## 2. The collision hypergraph

Use vertices $(i,x)$ with $x\in C_i$. Put an edge on four vertices at **four distinct positions** whenever their four values have an equal sum partition into two pairs. This is a simple 4-uniform hypergraph. The actual marks of any valid realization form an independent set. Indeed, different unordered pairs of actual marks, even with repeated elements, cannot have the same sum, since canceling across two such representations gives a repeated nonzero difference.

Write $P$ in estimates for a quantity bounded by some fixed power of $\log(2n)$, where the exponent may increase from line to line. There are at most $nP$ vertices. A pair of vertices is in at most $P$ edges. If they are at the same index there are none. Otherwise the other two values have a prescribed sum or a prescribed signed difference. The actual witness marks at the two other positions then have sum or signed difference within $2U$ of that integer. For each integer in the resulting interval there are at most two ordered witness pairs in the sum case and at most one in the difference case, since the difference between distinct marks is nonzero. Each witness pair of positions has at most $(2U+1)^2$ choices for the other vertices. This proves the pair bound. The maximum degree is at most $nP$ as well, by summing the pair bound.

We give a self-contained reduction which preserves each particular independent set and leaves at most $n^2/L^6$ edges. Its output depends on a short list of instructions, so all outcomes together form a small covering family.

## 3. A deterministic reduction with few recorded vertices

Here is the elementary recursive step. It works with $r$-uniform hypergraphs, allowing repeated edges counted with multiplicity. There are at most $nP$ vertices. Let $d_r=n^{(r-1)/3}$. Assume there are at least $nd_r/P$ edges, maximum degree at most $Pd_r$, and for $r\ge2$ maximum pair degree at most $P$. Given any independent set $B$, one can identify at least $n/P$ vertices outside $B$ by specifying at most $n^{2/3}P$ vertices and a bounded number of delimiters. The hidden logarithmic powers are uniform for $1\le r\le4$. This means that for any fixed logarithmic powers in the hypotheses, some fixed powers suffice for the conclusions.

For $r=1$ take all vertices supporting singleton edges. Their number is at least the edge count divided by the maximum degree. For $r\ge2$ let $H$ be the current hypergraph, with original edge count $e$, and start an empty $(r-1)$-uniform multihypergraph $G$ on the same vertex set. Fix a deterministic tie order. While more than $e/2$ edges remain in $H$, perform the following operations.

1. Query a vertex $v$ of maximum remaining degree for membership in $B$. For a negative answer save $v$ among the vertices known to be outside $B$. For a positive answer record $v$ and append to $G$ all the current edges through $v$ with $v$ deleted, with multiplicity.
2. Delete from $H$ all edges containing $v$. Also delete all edges in $H$ meeting any vertex whose degree in $G$ has reached $d_{r-1}$.

The set $B$ remains independent in $G$ since the deleted vertex of each appended edge was in $B$. Each addition batch increases any vertex degree in $G$ by at most the pair bound $P$ in $H$. A vertex reaching the threshold receives no further edges. Hence the maximum degree in $G$ is at most $d_{r-1}+P\le P d_{r-1}$ with a possibly larger logarithmic power. For $r-1\ge2$, a pair of vertices of $G$ occurs together no more often than in the original $H$, since each original edge is used at most once. Thus $G$ has at most $nP d_{r-1}$ edges, whereas each positive answer adds at least $e/(2nP)\ge d_r/P$ edges by the maximum-degree choice. There are at most $n^{2/3}P$ positive answers.

At least $e/2$ original edges were deleted. If there are fewer than $n/P$ negative answers for a sufficiently large logarithmic power, the number of vertices reaching threshold must be at least $n/P$ for another fixed power. In detail, the union of queried and threshold vertices has size at least $e/(2\Delta_1(H_{\rm original}))\ge n/P$, and $n^{2/3}P$ is negligible compared with $n/P$. We may simply return the negative answers if there are at least $e/(6\Delta_1(H_{\rm original}))$ of them. Otherwise at least that many vertices reached threshold for large $n$. In that case $G$ has at least $n d_{r-1}/P$ edges, by summing their degrees and dividing by $r-1$. Apply the recursive step to $G$.

The decoder reproduces each query and update using the list of positive answers for that call. Each vertex is queried at most once per call, since all of its incident edges are removed. No negative answers need to be encoded. The recursion has depth at most four.

Apply this step to the hypergraph induced by the current candidates whenever it has more than $n^2/L^6$ edges. Remove the identified vertices outside the given independent set and repeat. There are at most $P$ iterations, since each removes at least $n/P$ vertices and the initial number is at most $nP$. The logarithmic powers in the estimates do not accumulate with the iterations. Each outer call starts from the original degree bounds inherited by induced subgraphs and the same lower edge threshold. The complete records have $n^{2/3}P$ entries of $O(\log(2n))$ bits, which is $o(n)$ bits. This proves the stated count of covering tuples, after including the preliminary data and dropping empty or unused outcomes.

## 4. Counting repeated labels

For each ordered pair of distinct index pairs producing the same label $z$, choose one representation of $z$ from each pair of menus. If the four positions are distinct, these four choices form an edge in the remaining hypergraph. Each edge accounts for at most $24$ such occurrences, since ordering its four vertices fixes both pairs and the label.

If the two pairs have the same left index, the two right witness marks differ by at most $4U$. There are $O(U)$ such ordered right pairs in total by distinct nonzero differences. There are at most $n+1$ choices of the common left index. The same argument holds for a common right index. If instead one pair ends at the start of the other, fix the shared index $i$. The other two witness marks have sum within $4U$ of $2S_i$, so there are $O(U)$ choices of their ordered indices for this $i$. For any configuration of three indices the number of common labels is at most $P$. Thus
$$
 \sum_z c_z(c_z-1)\le 24n^2/L^6+nP=o(n^2),
$$
as claimed.

## 5. The two-endpoint inequality

For nonempty finite subsets $A,B$ of the integers,
$$
 |A-B|\ge |A|+|B|-1.
$$
In fact $A-\max B$ and $\max A-(B\setminus\{\max B\})$ are disjoint and both lie in $A-B$. Consequently $2|D_{ij}|\ge w_i+w_j$. For any collection $E$ of index pairs whose possible differences all lie in a finite set $Z$, with $d_i$ the number of incident pairs,
$$
 \sum_i d_i w_i
 \le 2\sum_{(i,j)\in E}|D_{ij}|
 \le 2\left(|Z|+\sum_z c_z(c_z-1)\right). \tag{3}
$$
Indeed a label of multiplicity $c$ is counted at most $1+c(c-1)$ times. The finite version of (3) is proved in Lean as `Packing357.packing`, with the multiplicities restricted to the selected pairs.

Take $X=\lfloor \theta n^2\rfloor$ for any fixed $0<\theta<\rho/(2R)$. Within each **whole** bin $j$ use all pairs of distinct positive indices $i<i+h$ in that bin with
$$
 1\le h\le H_j=\left\lfloor\frac{X-2U}{x_j n}\right\rfloor .
$$
For any realization the true difference is at most $h x_j n$. All possible differences are positive by menu ordering and at most $X$ by the error bound. Every retained position in bin $j$ is incident to $2H_j$ pairs because $H_j\le\lceil\rho n\rceil$ for large $n$. Substituting into (3) and dropping the nonnegative charges at other positions gives
$$
 \sum_{i\in I} H_{j(i)}w_i\le X+o(n^2).
$$
Since $H_j=(1+o(1))X/(x_j n)$ uniformly for fixed $R$, this is (2). This proves Theorem 1. $\square$

**Untrimmed version.** For fixed $R$ the same bound (2) holds even with all $1\le i\le k$ included. Take $X=\lfloor n^2/L^4\rfloor$. Then the repeated-label error $24n^2/L^6+nP$ is $o(X)$. For each bin omit just its first and last $H_j$ indices, possibly the whole bin. The argument above gives (2) on the remainder. There are $O_R(n/L^4)$ omitted indices and their individual weighted costs are $O_R(L^3)$. Adding them back costs $O_R(n/L)=o(n)$. In particular, for $R=1$ each tuple has $\sum_{i=1}^k(2m_i-1)\le n+o(n)$ across the full list.

## 6. A direct upper bound without finite searches

Already $m^3\le 2^{2m-1}$ for all integers $m\ge1$, by checking $1$ and $2$ and using $(1+1/m)^3\le27/8<4$ thereafter. Thus, after fixing the excluded terms, there are at most $2^{(1+o(1))n/3}$ fillings of each tuple. Lean verifies the finite product inequality as `Packing357.menu_choices`.

One can improve this using the fact that the terms themselves are distinct integers. Let $\lambda=9/50$ and
$$
 G(x)=\max\left(0,\max_{m\ge2}\{\log m-\lambda(2m-1)/x\}\right)
 \quad(0<x\le1),\qquad G(0)=0.
$$
For each retained position $\log m_i\le\lambda w_i/x_{j(i)}+G(x_{j(i)})$. Each bin has at most $n/R+1$ occupied integers. By (2) the logarithm of the number of retained fillings is at most
$$
 (1+o(1))\lambda n+(n/R+1)\sum_{j=1}^R G(j/R).
$$
The terms outside the retained intervals can be fixed at a cost of at most $\sum_{s\le 2R\lceil\rho n\rceil}\binom ns$ choices, since their positions are specified and their values increase. They and the retained marks determine the list successively. Include the subexponential number of tuples, lengths and bin sizes. Let $n\to\infty$, then $\rho\downarrow0$ for each fixed $R$, then $R\to\infty$. The excluded choices cost zero in this limit by the binomial bound. Thus
$$
 \limsup \frac{\log V(n)}{n}\le \lambda+\int_0^1 G(x)\,dx. \tag{4}
$$
Only the terms $2$ and $3$ matter, since $\log(4/3)<2\lambda$ and the incremental benefit decreases thereafter. Set $u=3\lambda/\log2$ and $v=2\lambda/\log(3/2)$. Then $0<u<v<1$. Integrating the $m=2$ expression on $[u,v]$ and the $m=3$ one on $[v,1]$ yields
$$
 \lambda+\log2\,(1-u)+\log(3/2)\,(1-v)
 +3\lambda\log u+2\lambda\log v
 \simeq 0.200974 .
$$
In particular the base from this direct argument is about $1.2226$. The separate transfer calculation uses strict convexity of the marks in addition to (2).
