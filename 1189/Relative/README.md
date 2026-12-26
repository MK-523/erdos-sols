# Erdős 1189 · A relative estimate from one progression

Let $I(k)$ count unordered sets of $k$ distinct integers greater than one for which some choice of one residue per modulus covers $\mathbb Z$, and no proper subset covers even after all residues are reassigned.

**One fixed seed suffices for almost every choice.** For Lebesgue-almost every $\alpha\in[0,1)$, the progression estimate below satisfies

$$
\boxed{\displaystyle \left|\frac{F_\alpha(k)}{I(k)}-1\right|\le 2^{-k}\quad\text{for all sufficiently large }k.}
$$

The same seed is used at every size. For each $K\ge10$, the measure of seeds that fail even once at $k\ge K$ is at most $2^{1-K}$. In particular, the bound holds simultaneously at every $k\ge10$ for a set of seeds of measure at least $511/512$. This gives relative precision for the count itself. Exponentiating the [second-order expansion for its logarithm](../SecondOrder/) would leave a large multiplicative uncertainty.

A deterministic alternative is the lower median $D(k)$ of the estimates over the finite seed space at size $k$. It satisfies $|D(k)/I(k)-1|\le2^{-k}$ for every $k\ge10$. Computing the full median sacrifices the savings of taking one progression. No particular seed such as $\alpha=0$ is guaranteed to work.

## Formula

Use the ordered list of codes defined below. Its length $M$ is a sum of products of row sizes, available without enumerating the codes. Let $A(j)$ be the local acceptance test on index $j$, starting at zero. Both $M$ and the test depend only on $k$. Put

$$
T=k^{120 k(1+\lfloor\log_2 k\rfloor)},\qquad q=\min\{p\ge T:p\text{ prime}\}.
$$

Let $P$ be the smallest positive power of $q$ at least $M$, and $C=\lfloor P/M\rfloor$. Set $r=\lfloor\alpha P^2\rfloor$, $x=r\bmod P$, $y=\lfloor r/P\rfloor$. Then

$$
\begin{aligned}
z_i&=(x+iy)\bmod P,\\
H_k(r)&=\sum_{i=0}^{T-1}\mathbf 1_{\{z_i<CM\}}\, A(z_i\bmod M),\\
F_\alpha(k)&=\frac{P}{TC} H_k(r).
\end{aligned}
$$

For a single size a uniform integer $r$ in $[0,P^2)$ suffices. The number $T$ of probes satisfies $\log T/\log I(k)\to0$. The constants are large. The displayed choice is already impractical at $k=10$.

## The code list

A position $(p,a)$ represents the prime power $p^{a+1}$, with $p$ prime, $p\le k+1$ and $0\le a\le k+1$. Use all words $w$ of length at most $k$ on these positions in lexicographic order. Repetitions are allowed. For $1\le j\le k$, let $B_j$ be the set of positions in the longest prefix of $w$ with

$$
\sum_{(p,a)\text{ distinct in the prefix}}(p-2)\le j.
$$

Write $L(d)=\{(p,a): p\text{ prime},\ a\ge0,\ p^{a+1}\mid d\}$. The options in row $j$ are the increasing list

$$
R_j(w)=\{2\le d\le 3\cdot2^{k-3}:L(d)\subseteq w,\ |L(d)\setminus B_j|\le\lfloor\log_2 k\rfloor\},
$$

where containment in a word means containment in its set of positions. Each word supplies one block with an independent choice in every row. Thus

$$
M=\sum_w\prod_{j=1}^k |R_j(w)|.
$$

Find an index's block by the cumulative lengths. Expand its offset in the row bases with the first row least significant. Blocks with a zero radix are empty. [IndexBook.lean](IndexBook.lean) proves the indexing is bijective.

### Local acceptance

1. Form the set $S$ of entries in the chosen rows. Reject if $|S|\ne k$.
2. Keep only its first representation. To find all representations of this one set, run through the words and tuples in $S^k$, keeping valid row choices whose image equals $S$. Compare their ranks. This step never requires testing an unrelated set of moduli.
3. Reject if $N=\operatorname{lcm}(S)>2^{k-1}$. Test whether $S$ can cover $[0,N)$ and whether any single deletion can do so. Accept exactly when the full test succeeds and every deletion fails.

A test branches on the modulus assigned to the least uncovered point. The point forces that modulus's residue. Remove the modulus and the points in the resulting class, then repeat. A branch succeeds if no points remain. Start over for each deletion. The period cutoff follows from the strict prime-factor budget $\sum_{p\mid N}(p-1)v_p(N)\le k-1$ and $p\le 2^{p-1}$. See [FirstGap.lean](FirstGap.lean) and [Canonical.lean](Canonical.lean).

## Proof

The [ordered digit argument](../Structure/Counting.md) supplies a word and row choices for every irreducible $k$-set. The product bound on these row choices, compared to the lower bound on the number of irreducible sets, gives the following inequalities for $k\ge10$ in [PackedFamily.lean](PackedFamily.lean).

$$
I(k)\le M\le I(k)\exp(53 k\log^2 k).
$$

The test accepts each irreducible set once. After the tail of length $P-CM$ is excluded, exactly $CI(k)$ of the $P$ residues pass. Since $P< (C+1)M\le2CM$, the probability of success in one probe is

$$
u=\frac{CI(k)}P\ \ge\ \frac{I(k)}{2M}.
$$

A uniform seed index $r$ makes $x,y$ uniform and independent modulo $P$. For $0\le i<j<T$, the difference $j-i$ is a unit modulo $P$ because $P$ is a power of $q\ge T$. Hence any pair $(z_i,z_j)$ determines $(x,y)$ uniquely. This proves pairwise independence, including the seeds with $y=0$. Consequently

$$
\mathbb E H_k=Tu,\qquad \operatorname{Var} H_k=Tu(1-u),\qquad
\Pr\!\left(\left|\frac{F_\alpha(k)}{I(k)}-1\right|>2^{-k}\right)
\le\frac{2^{2k}}{Tu}\le2^{-k}.
$$

The last step uses $T\ge 2\exp(53k\log^2 k)2^{3k}$. The variance is calculated by finite sums in [PairSampling.lean](PairSampling.lean). [Padding.lean](Padding.lean) and [Probe.lean](Probe.lean) transfer the bound to the actual indices. The error region is contained in a union of intervals of length $1/P^2$, one for each exceptional seed index. Summing the bounds over $k\ge K$ gives $2^{1-K}$. Since this tends to zero, almost every seed has only finitely many failures. More than half the estimates lie in the required interval at every $k\ge10$, so the lower median lies there too.

## What gets cheaper

The previous [relative equivalent](../Structure/Structure.md) reduced the number of least common multiples but could still build a large family of sets for each one. Here the work for a single seed is local to $T$ codes. [SampleSize.lean](SampleSize.lean) proves $\log T/\log I(k)\to0$. [AlmostSure1189.lean](AlmostSure1189.lean) proves the uniform tail bound and the almost-everywhere result. [Median1189.lean](Median1189.lean) proves the deterministic bound, including ties. [Relative1189.lean](Relative1189.lean) gives the limits in both directions and connects them to the [catalog definitions](../SecondOrder/Catalog1189.lean).

The following bit-cost discussion is separate from the formal probe count. There are at most $(k+2)^{3k}$ words. Each row scans at most $3\cdot2^{k-3}$ integers, which can be factored by trial division. Use the sum of block sizes for $M$, including in the range check when reading an index. The equality in `volume_eq` justifies this substitution. Duplicate checking needs at most $k^k$ tuples per word. A first-gap test on a surviving period has at most $\sum_{j=0}^k k!/(k-j)!<e k!$ nodes, with at most $2^{k-1}$ points per node. Bertrand's postulate gives $q\le2T$, so even trial division suffices within $\exp(O(k\log^2 k))$ operations. The sizes $M,P,T$ have $O(k^2)$ bits. A uniform rank below $P^2$ can be drawn by rejection from binary strings with fewer than two attempts on average.

Thus one uniformly sampled progression admits an expected $\exp(O(k\log^2 k))=I(k)^{o(1)}$ bit-operation implementation. The Lean theorems count probes and certify the mathematics. They do not analyze the execution time of the Lean evaluator. This result still uses a finite covering test on sampled codes. Finding a simple smooth expression with vanishing relative error remains open in this work.

## Verification

The final module uses 461 local base modules, 44 from the structural supplement, the catalog comparison from the second-order project, and 14 new modules. The sampling result does not require the quantitative prime number theorem. The [source build log](lean-output.txt) records the axiom checks. The [replay log](kernel-replay.txt) records the result of checking the entire import closure from an empty environment.

For a clean checkout, use Lean 4.33.1 with the [base project pins](../Proof/lakefile.toml). Starting at the repository root, run

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
lake env sh ../Structure/verify.sh
lake env sh ../Relative/verify.sh
~~~

A separate [Python check](small.py) compares the code list with direct residue enumeration for $k=5$. All 462 possible sets in the known range were tested. Both methods give just $\{2,3,4,6,12\}$. The raw list has 314,748,875 indices, and its first accepted rank is 1201. This checks the encoding below the theorem's threshold. It does not test the asymptotic numerically.

This AI-assisted work uses the earlier digit packing and count bounds in this repository. For the earlier literature, including Juan Rusakiewicz Serna's enumeration result, see the [source comparison](../SecondOrder/Novelty.md). No claim of priority or independent peer review is made.
