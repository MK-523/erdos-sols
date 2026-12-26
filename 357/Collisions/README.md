# Ordered collisions of consecutive sums

Let $1\le a_1<\cdots<a_m\le n$ and $S_j=\sum_{i=1}^j a_i$, with $S_0=0$. Write $r(v)$ for the number of nonempty blocks of sum $v$. We count **ordered** pairs of different blocks with the same sum,

$$
T(S)=\sum_{v>0}r(v)(r(v)-1).
$$

The question here is whether, for **every** fixed $\delta>0$, all sufficiently large lists with $m\ge\delta n$ satisfy $T(S)>(m+1)/2$. **This remains open in this work.** The results below concern arbitrary increasing lists, except where a fit is explicitly required.

## What would suffice at small densities

The following statements are equivalent. The equivalences are proved in Lean in [Reduction.lean](Reduction.lean) and [Diagonal.lean](Diagonal.lean).

1. At every fixed positive density, $T>(m+1)/2$ for all sufficiently large $n$.
2. At every fixed positive density, $T/(m+1)\to\infty$ uniformly.
3. For every pair of integers $C,D\ge 0$ there is an integer $d\ge\max(1,D)$ such that for all sufficiently large $n$ and $m\ge n/d$, one has $dT>C(m+1)$.
4. There is **one** integer function $g(m)\to\infty$ for which every list of length $m$ with terms at most $m g(m)$ satisfies $g(m)T/(m+1)\to\infty$ uniformly.

In statement 4 the lower bound on $T$ may be sublinear in $m$. We have no function $g$ for which this estimate has been established.

### Why the factor $g(m)$ is available

Count unordered collisions according to their greater right endpoint. Let $d_j$ be the number first appearing at $j$, so that $T=2\sum_j d_j$. For every integer $b\ge1$ we can choose

$$
R_i=2bS_i+z_i,\qquad z_0=0,\quad 0\le z_i<b
$$

so that the new list of gaps is strictly increasing, lies in $[1,3bn]$, and satisfies

$$
d_j(R)\le \left\lfloor d_j(S)/b\right\rfloor
\quad\text{for every }j,\qquad bT(R)\le T(S).
$$

Indeed the original gap between successive terms is at least one, and the perturbation of a second difference has magnitude at most $2(b-1)$. Distinct original block sums cannot become equal, since the perturbation of their difference has the same bound. When choosing $z_j$, each original collision ending at $j$ fixes at most one choice that retains it. The other three indices are earlier, even if two coincide. Use a choice with at most the average number of retained collisions. Later choices leave this endpoint unchanged. See [Perturb.lean](Perturb.lean) and [Greedy.lean](Greedy.lean).

For instance, suppose statement 4 holds and $n\le d_0m$. For large $m$ choose $b=\lfloor g(m)/(3d_0)\rfloor$. Then

$$
3bn\le g(m)m,\qquad
\frac{g(m)T(R)}{m+1}\le 6d_0\frac{T(S)}{m+1}.
$$

The left side diverges by statement 4. This proves statement 2. Conversely, use the largest $d\le m$ such that all lists of length $m$ with terms at most $dm$ have $T>d(m+1)$, taking zero if there is none. Under statement 2 every fixed positive $d$ is eventually eligible. This gives a function $g$ as in statement 4.

### Relation to the original question

[GrowthBridge.lean](GrowthBridge.lean) connects these statements to the definitions of the maximum length $f(n)$ and list count $V(n)$ in [ListEntropy.lean](../ListEntropy.lean). Each of statements 1–4 implies both $f(n)=o(n)$ and $V(n)^{1/n}\to1$.

There is also an exact characterization of the **one-collision** goal. At every fixed positive density, the maximum over $j$ of $d_j$ must tend to infinity if and only if $f(n)=o(n)$. Indeed, a uniform bound on all $d_j$ would let us take a fixed $b$ larger than that bound, keeping the list at positive density while removing every collision. An unbounded maximum alone gives no linear lower bound on $\sum_j d_j$. We do not claim that the one-collision goal implies statement 1.

## A verified bound for dense lists

[Threshold.lean](Threshold.lean) proves, for $n\ge300$ and any integer $r\ge0$ with $r(r+1)\ge2n$,

$$
180m\le88n+180r+45T+1710.
$$

In particular $315m>176n+360r+3465$ suffices for $2T>m+1$. Taking $r=\lceil\sqrt{2n}\rceil$ gives every fixed density strictly greater than $176/315\approx0.55873016$. The theorem `threshold_terms` starts from the terms themselves, with an explicit size threshold. [CollisionCount.lean](CollisionCount.lean) relates the literal ordered count to twice the number of unordered collisions.

The proof counts suffix sums at most $n$, saving unused places in $(n/2,2n/3]$ for missing terms. It then compares six consecutive terms near $5t$ with five near $6t$. If the shared endpoint $5t$ is missing, a replacement uses the six terms in $[5t-3,5t+3]\setminus\{5t\}$ and the five in $[6t-2,6t+2]$. Both sums equal $30t$. This prevents one missing integer from spoiling two comparisons. The proof counts the companion equalities separately and verifies that none was already charged to the suffixes.

## Tests that reach arbitrarily small positive densities

For every integer cap $B\ge0$, the [suffix count](Coverage.lean) gives

$$
 2\sum_{i=1}^m\min\{i,\lfloor B/a_i\rfloor\}\le2B+T.
$$

Each counted length gives a block ending at $i$ with sum at most $B$. Among all the blocks, keep one for each different sum. Each remaining block accounts for a distinct unordered collision. [Blocks.lean](Blocks.lean) proves this counting step for any family of blocks.

Three consequences are verified in Lean.

* [ManyScales.lean](ManyScales.lean) tests the $s$ prefixes ending at $r_j=2^{j+1}L$, $0\le j<s$, where $2^s\mid L$ and $2^s L\le m$. If $h$ of these satisfy $a_{r_j}\le K r_j$, then $T\ge 2(h-2K)L^2$. The successful tests can be scattered. In particular, if $m+1<4L^2$ and $T\le(m+1)/2$, then **at most $2K$** of the tests succeed. For the proof take $B=2KL^2$. Each successful test supplies at least $L/2^j$ lengths at each of the $2^jL$ endpoints in $(2^jL,2^{j+1}L]$.
* [InitialScales.lean](InitialScales.lean) proves a quadratic lower bound at every fixed positive density for terms below a linear upper bound. Take integers $d,K\ge1$, $n\le dm$, $M=2^{2K+1}$ and $a_i\le A+(K-1)i$. If $n\ge 2dM^2$ and $2dMA\le n$, then $n^2\le(2dM)^2T$. This allows an offset $A=o(n)$ and forces $2T>m+1$ for sufficiently large $n$. The extra upper bound on $a_i$ is essential to this argument.
* [Reciprocal.lean](Reciprocal.lean) proves the integer form of $2L^2\sum_{i\ge L}1/a_i\le 2L^2+2m+T$. Its theorem allows any denominator $P$ and uses $\lfloor P/a_i\rfloor$. A common multiple gives the exact reciprocal version.

For example, all terms of a list of length $m\le n/3$ can lie above $2n/3$. The sum of their reciprocals is less than $1/2$, so even the original suffix count has left side less than $B$ for positive $B$. This explains why those tests alone cannot resolve the general case. Such lists can still have many actual collisions.

## Written results outside the Lean replay

* [Weighted.md](Weighted.md) gives the sufficient density $46976/84375\approx 0.55675259$ by combining thirteen bands. [WeightedCertificate.lean](WeightedCertificate.lean) verifies the arithmetic deduction given the thirteen inequalities, the weighted base estimate, the collision budget and the small deficit estimate. Their combinatorial proofs are by hand. [Improvement.md](Improvement.md) gives the unweighted argument behind the six-versus-five comparison.
* [Scattered.md](Scattered.md) gives a superlinear lower bound when a positive fraction of the prefix marks stay within bounded distance of a single quadratic. The indices can be scattered. The fit is an additional assumption.
* [Waiting.md](Waiting.md) bounds the mean waiting time for representations by three marks under the small-collision hypothesis.
* [Transfer.md](Transfer.md) gives $\lceil m/2\rceil\le f(\lceil Cn(1+T)^{4/7}\rceil)$ for an absolute constant $C$. This would suffice with $f(N)=o(N^{7/11})$, itself stronger than the original sublinearity conjecture.

## Replay

From this directory, run `sh replay.sh` to use the parent project's pinned Lean and Mathlib versions. With matching compiled dependencies on the Lean search path, run `sh replay.sh --prebuilt`. The script compiles the integer portion of the parent `ListEntropy.lean` through `count_from_maximum` in a fresh temporary directory, excluding the separate real asymptotic corollary and its import. It then checks 27 collision modules with warnings treated as errors. [Replay.txt](Replay.txt) records the prebuilt run and axiom reports. All conditional results retain their hypotheses.

