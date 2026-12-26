# Rerouting maximal chains of subsets

This note supplies the local ordering lemma for Five.md. All logarithms are natural. An order of a set of m labels is identified with the chain of its prefix sets from the empty set to the full set. A family of forbidden sets is specified in advance. A legal set is outside this family. At a set of rank i, its forward and reverse degrees below mean the fractions of its $m-i$ immediate successors and its i immediate predecessors that are forbidden. We only use directions with at least one neighbor. These degrees are defined even at forbidden sets.

## 1. Rerouting in the middle of a chain

Fix $0<B<1/4$ and
$$
 K=\frac{2}{1+\sqrt{1-4B}},\qquad K=1+BK^2.
$$
First consider a rectangular array with I rows and J columns. At most a B fraction of the cells in each row and in each column are blocked. Given nonnegative row demands $r_x\le K/I$ with sum at most one, they can be placed in the unblocked cells with column sums at most $1/J$ and cell entries at most $K^2/(IJ)$.

Indeed send flow from the source into the rows with capacities $r_x$, then through the allowed cells with the stated capacities and finally from the columns to the sink with capacity $1/J$ per column. For a cut, let a be the fraction of rows on the source side and b the fraction of columns on the sink side. The fraction of all cells that are allowed and cross this cut is at least $ab-B\min(a,b)$. Thus the max-flow min-cut theorem gives the desired result if
$$
 K^2(ab-B\min(a,b))\ge \min(1,Ka)+b-1 .
$$
In b it suffices to check $0,a,1$ by linearity on the intervening intervals. Zero is immediate and one uses $K^2(1-B)\ge K$. At $b=a$ and $a\le1/K$ the difference is $(Ka-1)^2$. At $b=a$ and $a\ge1/K$ use $K^2(a-B)\ge1$.

Consider an m-label chain. We want legal vertices only from rank d through rank $m-d$, where $1\le d<m/2$. Fix a threshold $\lambda$ with
$$
 \lambda(1+1/d)\le B.
$$
Write $f_t^+, f_t^-$ for the fractions of all t-sets that have forward or reverse degree, respectively, greater than $\lambda$. We construct a **subprobability** on chains, allowing some mass to be discarded. Its mass is at least
$$
 1-\sum_{i=d}^{m-d}(K f_{i-1}^+ + f_{i+1}^-). \tag{1}
$$
It has the desired legality and at every processed rank assigns mass at most $K/\binom mi$ to each i-set.

Start with uniform flow on the Boolean lattice, one unit in all, giving each i-set mass $u_i=1/\binom mi$. Process ranks $i=d,\ldots,m-d$ from left to right. Just before processing i the current flow into each i-set S is at most $u_i$ and each incoming edge carries at most $K u_i/i$. Portions of chains beyond that set can be taken uniformly conditional on the prefix. This holds initially, and we explain its preservation. All masses are absolute, without renormalization.

Discard histories whose rank $i-1$ set has forward degree exceeding $\lambda$. The cost is at most $K f_{i-1}^+$ by the preceding rank bound, or by initial uniformity at the first step. Call a rank $i+1$ set Y exceptional if its reverse degree exceeds $\lambda$. We will discard all mass sent to exceptional Y.

At each legal S send the incoming flow uniformly over children. At each forbidden S the rows of the array are $x\in S$, and the columns are $y\notin S$. The demand $r_x$ is the mass entering from $S-x$ divided by $u_i$. Here adding or subtracting a label means adjoining or deleting it. In a row of positive demand and a column with $S+y$ nonexceptional, block a cell exactly when $S-x+y$ is forbidden. Elsewhere leave the cells available. The proportion blocked in a positive row is at most $\lambda(m-i+1)/(m-i)\le B$ by the forward-degree check, and in a nonexceptional column at most $\lambda(i+1)/i\le B$ by reverse degree. The array lemma applies.

Split the incoming mass in that row by the array, multiplying by $u_i$. For the portion in cell $(x,y)$ replace the two edges through S by
$$
 S-x\ \longrightarrow\ S-x+y\ \longrightarrow\ S+y .
$$
The two orders of the steps use the same labels. For columns leading to exceptional children discard the mass instead. At every S the total originally allotted to each child is at most $u_i/(m-i)$ by the column bound or uniform sending. Hence the total originally allotted to any child is at most $u_{i+1}$, so the discards here cost at most $f_{i+1}^-$. Conditional on surviving to the child give the chain a uniform continuation beyond it.

Fix a surviving edge $T\to Y$ between ranks i and $i+1$. Direct flow contributes at most $u_i/(m-i)$. Every contribution from a forbidden parent S of Y uses one specific cell in that parent's array, since $S=Y-y$ and $T=Y-x$. There are at most $\lambda(i+1)\le Bi$ such parents. Thus this edge carries at most
$$
 \frac{u_i}{m-i}\left(1+BK^2\right)=\frac{K u_i}{m-i}=\frac{K u_{i+1}}{i+1}.
$$
This proves the induction hypotheses for the next step. The outgoing edge bound also gives the claimed mass bound on the processed rank i. Later steps preserve all its vertices except for possible discards. This proves (1).

## 2. Filling a short gap at either end

We give a separate lemma with a coarse probability bound. It is used on very few ranks. Let
$$
 d=10^{18},\qquad g\in\{d,2d\},\qquad w=\lceil100\log g\rceil.
$$
In a g-label chain suppose the empty and full sets are legal. Call a set bad if its forward degree exceeds $0.2455$. In the reverse direction apply this definition to the family of complements of forbidden sets. Suppose in each direction the sum of the fractions of bad sets at ranks $0\le t<\lceil g/2\rceil$ is at most $g^{-100}$. Then there is a probability law on legal chains assigning each specified t-set at most $10^{1300}/\binom gt$.

Take a uniform input order. Use its first $\lfloor g/2\rfloor$ arrivals in the forward direction and read the remaining arrivals from the end in the reverse direction. In either direction maintain the set T of served labels and a queue of pending labels. Call the first pending label a when present. Before each arrival stop unsuccessfully if T, or $T+a$ when tested, is bad. The tested ranks do not exceed the number of arrivals already seen.

For an arriving x, if $T+x$ is forbidden append x to the queue without serving anything. Otherwise serve x. If a was present and $T+x+a$ is legal also serve a immediately, removing it from the queue. If this last test fails keep a pending. Each service creates a legal vertex. Stop unsuccessfully if an excursion starting from the empty queue has run w arrivals without returning to empty.

Up to these stops, at most w labels are pending and at least $g/2$ labels are available before an arrival. The conditional chance of an increase in queue length is at most $\alpha=0.247$ by the first test, since $0.2455(1+2w/g)<\alpha$. At positive length the chance of a decrease is at least $1-2\alpha$ by both tests. Compare this process to the walk that goes up with probability $\alpha$, stays with probability $\alpha$, and goes down, floored at zero, otherwise. The walk dominates when started at stationarity. Indeed use the same uniform number at each decision, putting increases at the low end and decreases at the high end, then sampling the actual label conditionally on that decision. This preserves the inequality of lengths until a stop. The stationary distribution is geometric with ratio $\alpha/(1-2\alpha)$ by balance on each consecutive pair. The probability of reaching the end with a nonempty queue is thus below $0.489$ in each direction.

For a possible start of a long excursion, after its first arrival the queue must be at one. On subsequent positive lengths the conditional exponential moment of the increment at base $z=\sqrt{(1-2\alpha)/\alpha}>1$ is at most
$$
 c=\alpha+2\sqrt{\alpha(1-2\alpha)}<0.955.
$$
The first increase contributes at most $\alpha z\le c$. Iterating, with paths killed at a return to zero or a failed preliminary test, bounds the probability that an excursion stays positive for w arrivals by $c^w$. The union bound per direction is $g c^w<10^{-6}$.

At any of the preliminary tests after r arrivals, a tested set contains all positions through $r-w$ of the input and uses only positions through r. For a specified tested size t this gives at most $w+1$ possibilities for r and at most $2^w$ position sets for each. Each fixed position set gives a uniform set of its size. Hence stopping for a bad set in either run costs at most $4(w+1)2^w g^{-100}<10^{-6}$ in total. The same position count applies to a visit of size t, including during a double service, using r through the arriving label. At a successful completion every label moves only within its own excursion.

The chance both runs complete with empty queues exceeds $0.02$. No independence between the two runs is needed. Join the forward service order with the reversal of the reverse service order and condition on success. The appropriate direction bounds the probability at any prescribed rank, using the complementary set in the reverse direction. The ratio to uniform is at most $50(w+1)2^w<10^{1300}$, proving the gap lemma.

## 3. The local ordering lemma

Use the following parameters:
$$
 u\ge10^{1600},\quad h=\lfloor u/100\rfloor,\quad
 10^{22}u\le M\le10^{24}u,\qquad d=10^{18}.
$$
Let $\beta=i/1000$ for $1\le i\le245$. Put
$$
 \lambda=\beta+0.0005,\quad B=\beta+0.001,\quad
 K=\frac2{1+\sqrt{1-4B}} .
$$
On M labels consider a forbidden family containing neither endpoint. At every rank, in each direction with $N\ge d/2$ possible immediate neighbors, suppose the fraction of sets with more than $\beta N$ forbidden neighbors is at most $N^{-200}$. Call this the global degree assumption.

In addition let each label have a nonzero residue value. For a proper nonempty set E of labels put
$$
 c_E=(M-|E|+1)/\binom M{|E|}.
$$
Suppose that among sets of sum zero we can set aside at most one E so the rest of these sets have total weight at most $\exp(-0.2u)$. We claim that there is a law on legal chains with no proper nonempty zero-sum segment, with the following comparison costs relative to uniform.

* There are constants $k_j\ge1$ for the individual proper ranks, determined by the length M and phase i alone, with $\sum_{j=1}^{M-1}k_j\le 1.0001KM$ and $\max_j k_j\le10^{1302}$. The ratio for any specified prefix set at rank j is at most $k_j$.
* For any k prescribed ranks and their prefix sets, $k\ge1$, the ratio is at most $\exp(0.05uk)$. Nonnested prescriptions are impossible.

### Sampling the labels for each section

Take a uniform reference permutation. Partition its positions deterministically into chunks of lengths between h and $2h$, for instance taking chunks of length h and appending any remainder to the last one. There are at most $10^{27}$ chunks. Within each chunk of length m use the middle flow of Section 1, with its own random order conditional on the unordered sets of labels in all the chunks. The mass lost in any chunk counts as failure. The starting set for a chunk is the union of all preceding chunks, so legality at a local vertex is given by adjoining it to this starting set. No assumption is made on legality at the ends of the chunks. Use independent choices in distinct chunks conditional on the unordered sets.

Here and below the following sampling observation is useful. In a uniform order, consider any fixed segment of positions and a rank inside that segment. Include in the starting set all labels before the segment. A uniformly chosen local set at that rank, joined to the starting set, is a uniform global set at the corresponding rank. Given it, the k potential local neighbors in either direction are obtained by a uniform k-subset of the N potential global moves in that direction. Thus, for $N\ge k\ge d/2$, the expected fraction of local sets with degree exceeding $\lambda$ in that direction is at most
$$
 N^{-200}+\exp(-2(0.0005)^2 k)\le 2k^{-200}. \tag{2}
$$
For the exponential estimate, on the global good event a sample without replacement of k zero-one indicators has exponential moment at most that of k independent indicators of mean $\beta$. Indeed its moment is the normalized elementary symmetric function of the exponentiated indicators, bounded by the kth power of their arithmetic mean by pair averaging. For a zero-one variable the logarithm of its centered exponential moment has second derivative at most $1/4$ by the tilted variance bound. Exponentiating and optimizing the exponential Markov inequality gives (2). The final inequality follows at $k=d/2$ and then by monotonicity.

By (1) and (2) the expected total mass lost in all middle flows is at most
$$
 10^{27}\cdot6\sum_{k\ge d}k^{-200}<10^{-12}.
$$
Each rank from d through $m-d$ inside each chunk is now legal. The gaps between these retained portions have length $2d$, with length d at the two outer ends. Their endpoints are legal.

### Filling the gaps

Replace the order in each gap while preserving its endpoint sets. Before this replacement, any nonnegative function of the two endpoint sets of one gap has expectation on surviving outcomes at most $K^2$ times its expectation under the original uniform reference order. To see this fix the unordered chunk sets. At an interior gap the endpoints depend on one rank in each of two independently sampled chunks. Apply the individual rank bounds from Section 1 and discard any requirements on the other chunks. At an outside gap only one such bound is needed.

Use Section 2 for each gap, with its fixed start, its given set of labels, and the induced forbidden family. For each direction, the sum of bad fractions in its hypotheses is a function just of these endpoint sets. For a uniform reference order its expectation is at most $2g(g/2)^{-200}$ by (2), since each relevant direction has at least $g/2$ possible neighbors and $\lambda\le0.2455$. Thus by Markov's inequality the chance on surviving outcomes that any gap fails its hypotheses is at most
$$
 (10^{27}+1)\cdot 2 K^2\max_{g=d,2d} 2g^{101}(g/2)^{-200}<10^{-12}.
$$
If no such failure occurs, sample legal orders in the gaps as in Section 2. Conditional on each pair of endpoint sets the probability at any interior rank of its gap is at most $10^{1300}$ times that of a uniform completion of the gap. Combining the endpoint comparison with this conditional estimate gives an unconditional ratio at most $K^2 10^{1300}$ on surviving outcomes at those ranks. The middle ranks keep the bound K from Section 1.

### Removing zero-sum segments and accounting for the cost

No final label is farther than $3h$ from its position in the reference permutation, since the chunk changes move labels by at most $2h$ and the gap changes by at most $2d$. If one E was set aside, reject unless two of its labels surround a label outside E in the reference permutation with both distances greater than $6h$. This prevents E from becoming consecutive. It has at least two elements because labels are nonzero. The cost is below $10^{-8}$:

* For $|E|\le\sqrt M$, two fixed labels of E are sufficiently separated to ensure the desired outside label if their distance exceeds $\sqrt M+12h+1$. The failure probability is at most $2(\sqrt M+12h+2)/(M-1)$.
* Otherwise put $b=\lceil32\sqrt M\rceil$. A fixed outside label lies in the first or last $b+6h$ positions with probability at most $2(b+6h)/M$. The probability that either the first or last b positions miss E is at most $2e^{-32}$. These bounds give the stated cost.

For a prescribed output prefix rank the possible input position sets giving that prefix contain every position through $j-3h$ and none after $j+3h$. This gives at most $2^{6h}$ possibilities at each rank j. For any k specified ranks the input position sets must be nested. Each fixed nested choice of the required sizes has exactly the uniform-order probability of the given prefix labels by permuting positions. A union bound gives an unconditioned joint ratio at most $2^{6hk}$.

For any specified segment starting position and label set, sum this joint estimate at its two endpoints over the possible prefix sets. The probability of any other proper zero-sum segment on surviving outcomes is therefore at most
$$
 2^{12h}\exp(-0.2u)<10^{-12}.
$$
Here $c_E$ is exactly the reference probability of occurring as a segment, since its possible starting positions are mutually exclusive.

The total success probability exceeds $1-10^{-6}$. Condition on success. The joint ratio is at most $2\cdot 2^{6hk}\le\exp(0.05uk)$. At the middle ranks use $k_j=K/(1-10^{-6})$, and at gap interiors use $k_j=K^2 10^{1300}/(1-10^{-6})$. There are at most $2d(10^{27}+1)$ gap interior ranks. Since $K<2$ and $M\ge10^{22}u$ with $u\ge10^{1600}$, these choices give all stated bounds. This completes the local lemma.
