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

## Shared means and changes of gap

[QCenters.lean](QCenters.lean) proves **linear_changes**. For each pair of natural numbers $C,t$ there are integers $D>0,N$ such that, whenever $n\ge N$, $n\le Cm$ and $T\le tn$,

$$
 m < D\,\#\{1\le j\le m-2 : a_{j+2}-a_{j+1}\ne a_{j+1}-a_j\}.
$$

Thus a positive-density family with only $o(m)$ changes of gap has $T/n\to\infty$. In particular $2T>m+1$ eventually for that family. The constants here are much larger than in the disjoint-piece estimates below. Neither periodicity nor a lower bound on the length of each arithmetic piece is required.

### Matching blocks by swapping lengths

Call $x$ a mean at length $d$ when some block of length $d$ sums to $dx$. Different lengths need not use the same center. For a positive integer $C$, suppose $A\subseteq[1,n]$ has at least $n/C$ distinct integers, each a mean at every odd length in $[H,K]$. For $H\ge2$ put

$$
 B=H!,\quad R=8BC,\quad K\ge B2^R+1,\quad n\ge\max(H,K!).
$$

[QDensity.lean](QDensity.lean) proves $T>tn$ if $H>8C^2(t+1)$. At least half the selected means admit a divisor that sends them into a short interval.

1. Let $E$ consist of $x\in A$ having no odd divisor in $[H,K]$. Choose $N$ to be the first multiple of $K!$ strictly above $n$, so $N\le2n$. Each $p=Bu+1$ with $0\le u<2^R$ divides $N$ and is coprime to every $x\in E$. In fact any common divisor is odd, and if it is smaller than $H$ it divides $B$ and hence divides one.
2. The sets $pE$ modulo $N$ are disjoint for different multipliers. If $px\equiv qy\bmod N$, reduction modulo $p$ gives $p\mid q$ and the reverse argument gives $q\mid p$. Also $|pE|\ge |E|/p$ since $x\mapsto (px\bmod N,\lfloor px/N\rfloor)$ is injective. Each dyadic range $2^j\le u<2^{j+1}$ therefore contributes at least $|E|/(2B)$ residues. This gives $R|E|\le2BN$ and $2C|E|\le n$. See [Dilates.lean](Dilates.lean), [QDyadic.lean](QDyadic.lean) and [QSieve.lean](QSieve.lean).
3. For each $x\in G=A\setminus E$ choose an odd divisor $d_x\in[H,K]$. There are at most $\lfloor n/H\rfloor$ positive quotients $x/d_x$. If $x\ne y$ share one, take the block with mean $x$ and length $d_y$, and the block with mean $y$ and length $d_x$. They have equal sums. Their means recover the ordered pair $(x,y)$, so this counts different collisions. Cauchy–Schwarz on quotient multiplicities gives $|G|^2\le\lfloor n/H\rfloor(|G|+T)$. See [QSelect.lean](QSelect.lean), [QWindows.lean](QWindows.lean) and [QFibers.lean](QFibers.lean). The final Lean arithmetic allows the weaker factor $\lfloor n/H\rfloor+1$. Since $2C|G|\ge n$, this suffices.

### From means to gap changes

For a term at index $i$ with $a_{i-b}+a_{i+b}=2a_i$ for $0\le b\le K$, [QSymmetry.lean](QSymmetry.lean) gives the mean $a_i$ at every odd length through $2K+1$. If $J$ counts changes of gap, at most $2K+(2K+1)J$ centers are lost to endpoints or proximity to a change. All remaining centers lie in arithmetic stretches. If the loss is at most $m/2$ and $n\le Cm$, we can apply the preceding result with $2C$ in place of $C$. For example take $H=8(2C)^2(t+1)+2$ and $K=H!\,2^{8H!(2C)}+1$. For $m>8K$, the conclusion $T\le tn$ then forces $m<4(2K+1)J$.

This argument also applies to the sums of consecutive groups of $h$ terms for any fixed $h$ by **grouped_changes_many**. A list can change its gaps at a positive rate, even after grouping. The proof gives no contradiction for all such lists.

### First differences at every fixed separation

The theorem **linear_mismatches** gives a stronger necessary condition in the original coordinates. Write $\Delta_i=a_{i+1}-a_i$. For each fixed integer $h\ge1$ and $C,t$ there exist positive constants $D,N$ such that for $n\ge N$,

$$
 n\le Cm,\quad T\le tn
 \quad\Longrightarrow\quad
 m < D\,\#\{i:1\le i,\ i+h+1\le m,\ \Delta_{i+h}\ne\Delta_i\}.
$$

Group consecutive terms into blocks of $h$, discarding an incomplete group at the end. A change of gap between three successive group sums requires a mismatch between some original gap and the one $h$ positions later. In fact, without such a mismatch, $a_{j+h}-a_j$ is constant across the first two groups, so the three group sums form an arithmetic progression. Each mismatch can be charged by at most two triples of groups. Use **linear_changes** on the grouped sums and [Stride.lean](Stride.lean) to compare collision counts.

Consequently even $o(m)$ exceptions to any one fixed period in the gap sequence force $T/n\to\infty$ at fixed positive density. Neither this argument nor the mean criterion shows that arbitrary positive-density lists have such a period. The constants depend on $h$, and no bound uniform in a growing $h$ is asserted.

## Progressions at any offset

These estimates can detect collisions even when every term is close to $n$. They require a sufficiently accurate local progression. They leave open the case of positive density alone.

### Intervals of integers

Write $H$ for the number of integers missing from $(a,a+w]$. For any integer $Q\ge1$ satisfying $2a\le Qw$ and $448Q(H+1)\le w$, [HighInterval.lean](HighInterval.lean) proves

$$
 w^2\le 256Q(H+1)T.
$$

For each $Q\le q<2Q$ try the two inclusive intervals of terms

$$
 [qt-(q+1)k,\,qt+q+(q+1)k],\qquad
 [(q+1)t+1-qk,\,(q+1)t+q+qk].
$$

They have lengths $(q+1)(2k+1)$ and $q(2k+1)$ and both sums are $q(q+1)(2t+1)(2k+1)/2$. When all the integers in the windows occur, they form consecutive blocks, even if the two windows overlap. The proof counts centers $t$ whose windows fit, charging each omission for the centers it rules out. The difference of the two lengths determines $k$, the shorter length then determines $q$, and the last term identifies $t$. [Ratios.lean](Ratios.lean) permits these counts to be added. [LongScales.lean](LongScales.lean) gives a separate estimate over a dyadic range of lengths.

Choosing $Q=\lfloor 2a/w\rfloor+1$ for $w>0$ gives an inequality with **no occupancy hypothesis**, also true for $w=0$. [Cubic.lean](Cubic.lean) proves

$$
 w^3\le(2a+w)(H+1)\max(448w,256T).
$$

In particular, if $2T\le m+1$, every interval inside $[1,n]$ satisfies $w^3\le896n^2(H+1)$.

### Missing terms and insertions

Take $0\le r<d$. In the $w$ cells indexed by $a<x\le a+w$, the expected term is $dx+r$. A cell consists of the integers from $dx+r$ up to but excluding $d(x+1)+r$. It is defective if its expected term is absent or it has any extra term. Write $H$ for the number of defective cells. This convention also checks for insertions in the last cell.

[APDensity.lean](APDensity.lean) proves, for $Q\ge 1$, $2a\le Qw$ and $2240dQ(H+1)\le w$,

$$
 w^2\le 3200d^2 Q(H+1)T.
$$

For $Q\le j<2Q$ let $q=2dj+1$ and $p=2d(j+1)+1$. Use $p(2k+1)$ consecutive progression terms centered at $q(dt+r)$ and $q(2k+1)$ centered at $p(dt+r)$. Both centers belong to the target residue class, and both sums equal $pq(2k+1)(dt+r)$. The integer part of the shorter length divided by the difference of the lengths is $j$. This separates the counts for different ratios. [APMatches.lean](APMatches.lean) and [CellCount.lean](CellCount.lean) give the matching and loss estimates.

[ProgressionErrors.lean](ProgressionErrors.lean) permits replacing $H$ by the size of the symmetric difference between expected and observed terms on the union of these cells. [APCubic.lean](APCubic.lean) proves

$$
 w^3\le (2a+w)(H+1)\max(2240dw,3200d^2T).
$$

If $d(a+w)\le n$ and $2T\le m+1$, then $w^3\le6400 d n^2(H+1)$. For fixed $d$ and $w$ proportional to $n$, this excludes even a progression altered by $o(n)$ insertions and deletions.

## Many disjoint pieces

Select $R$ disjoint stretches of respective lengths $w_i+2$ in the list. Suppose each is an arithmetic progression of positive step $d_i$. These stretches can have different lengths, starting terms and steps, and need not cover the list. Set $W=\sum_i w_i$. For any integer $L$ with $L^2\ge6400n$, [Pieces.lean](Pieces.lean) gives

$$
  \sum_i w_i^2\le L(2n+T),\qquad W^2\le R L(2n+T).
$$

To see why the steps disappear, apply the cubic inequality to each stretch, dropping its first term so the first quotient is positive, and retaining its last term as a boundary. If $T_i$ is the ordered collision count internal to that stretch, [PieceArithmetic.lean](PieceArithmetic.lean) gives $w_i^2\le L(w_i+d_iw_i+T_i)$. Both $w_i$ and $d_iw_i$ are at most the stretch's span. [SpanSum.lean](SpanSum.lean) bounds the sum of the spans by $n$, and [Slices.lean](Slices.lean) proves $\sum_i T_i\le T$. Apply Cauchy–Schwarz.

### Periodic gaps

Group the original terms into consecutive groups of $h$ terms, dropping any incomplete final group. Select disjoint stretches of $w_i+2$ **groups**. In the original terms of stretch $i$ assume $a_{j+h}=a_j+D_i$ whenever both indices belong to the stretch, where $D_i>0$. Then successive group sums differ by $hD_i$. [Stride.lean](Stride.lean) shows that the grouped list is strictly increasing and that its collisions inject into the original ones. [PeriodicPieces.lean](PeriodicPieces.lean) therefore gives

$$
 W^2\le R L(2hn+T),\qquad L^2\ge6400hn.
$$

[PieceThreshold.lean](PieceThreshold.lean) proves the explicit consequence

$$
 n\le CW,\quad 2T\le m+1
 \quad\Longrightarrow\quad n\le(480C^2R)^2h^3 .
$$

For fixed $C,h$, a list with few collisions therefore needs at least a constant times $\sqrt n$ such pieces to reach this coverage. The case $h=1$ includes arbitrary disjoint arithmetic progressions of consecutive terms.

## Written results outside the Lean replay

* [Weighted.md](Weighted.md) gives the sufficient density $46976/84375\approx 0.55675259$ by combining thirteen bands. [WeightedCertificate.lean](WeightedCertificate.lean) verifies the arithmetic deduction given the thirteen inequalities, the weighted base estimate, the collision budget and the small deficit estimate. Their combinatorial proofs are by hand. [Improvement.md](Improvement.md) gives the unweighted argument behind the six-versus-five comparison.
* [Scattered.md](Scattered.md) gives a superlinear lower bound when a positive fraction of the prefix marks stay within bounded distance of a single quadratic. The indices can be scattered. The fit is an additional assumption.
* [Waiting.md](Waiting.md) bounds the mean waiting time for representations by three marks under the small-collision hypothesis.
* [Transfer.md](Transfer.md) gives $\lceil m/2\rceil\le f(\lceil Cn(1+T)^{4/7}\rceil)$ for an absolute constant $C$. This would suffice with $f(N)=o(N^{7/11})$, itself stronger than the original sublinearity conjecture.

## Replay

From this directory, run `sh replay.sh` to use the parent project's pinned Lean and Mathlib versions. With matching compiled dependencies on the Lean search path, run `sh replay.sh --prebuilt`. The script compiles the integer portion of the parent `ListEntropy.lean` through `count_from_maximum` in a fresh temporary directory, excluding the separate real asymptotic corollary and its import. It then checks 65 collision modules with warnings treated as errors. [Replay.txt](Replay.txt) records the Lean 4.33.1 output from the [clean GitHub Actions run](https://github.com/MK-523/erdos-sols/actions/runs/51907641957), including 166 axiom reports. The workflow checks the reports against `propext`, `Classical.choice` and `Quot.sound`. All conditional results retain their hypotheses.

