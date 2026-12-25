# Erdős 1189 · The least possible largest modulus


Let $S$ be a finite set of distinct integers greater than one. It covers if there is one residue $a_d$ for each $d\in S$ such that every integer $x$ satisfies $x\equiv a_d\pmod d$ for at least one $d\in S$. It is irreducible if it covers and **no proper subset covers under any new choice of residues**. Write $m(k)$ for the minimum of $\max S$ over irreducible sets of size $k$. Such sets exist exactly when $k\ge5$.

## Result

For natural logarithms, put $\alpha=1-\log 2$. The unconditional theorem is

$$
\boxed{\displaystyle\lim_{k\to\infty}\frac{m(k)}{k}
=\frac{1}{1-\log 2}=3.258891353\ldots}
$$

The stronger construction statement holds for each $0<\varepsilon<\alpha/2$. For every sufficiently large integer $x$, **every** integer $k$ in $[\varepsilon x,(\alpha-\varepsilon)x]$ occurs as the cardinality of an irreducible subset of $\{2,\ldots,x\}$. In particular there are no gaps in that interval. The theorem uses no monotonicity of $m(k)$.

The asymptotic theorem is `E1189.minimum_asymptotic` in [JointAll.lean](Proof/JointAll.lean). Its first conjunct identifies an attained minimum for every admissible size. Its second gives the limit. `E1189.any_minimum` proves the same limit for any function satisfying the minimum specification. The full interval and exact cardinality domain are in [JointComplete.lean](Proof/JointComplete.lean). [Minimum1189.lean](Proof/Minimum1189.lean) also applies this theorem to the three-operation expression. These results have no unproved construction hypothesis.

## How the proof closes

**1. The obstruction.** For $x\ge12$ define the finite set

$$
P(x)=\{2\le d\le x\mid p^a(p+1)\le x
\text{ for every prime power }p^a\mid d,\ a\ge1\}.
$$

Every irreducible set of height at most $x$ lies in $P(x)$. The formal sieve proves $|P(x)|/x\to\alpha$. Evaluating this at $x=m(k)$ gives the lower bound. For intuition, the leading exclusions come from prime divisors above $\sqrt{x}$, whose multiples below $x$ are disjoint. Prime powers and the boundary of this range do not affect the leading density.

**2. A dense supply of products.** The construction partitions primes into small, medium and large ranges. A retained integer has a tuple of large primes, at most one prime in each participating medium group and a small multiplier. The estimates account for collisions, boundary effects and auxiliary primes. They leave $(\alpha-o(1))x$ available integers in the sense of arbitrary fixed error and sufficiently large height. Fixed integral exponents are chosen before taking the height large. The actual cardinalities are filled by reserving changes of size one and using them to absorb the last gap in a sum of larger changes.

**3. Creating rows.** A row consists of labels with the same product of outside primes. Its labels get distinct small multipliers. The proof includes a separate capacity calculation for products with no medium prime. A selector row reserves all required top powers of the small primes. The Chinese remainder theorem transfers coverage between residue coordinates and integers. The proof of necessity also permits the base residues to change.

**4. Forcing every label.** At a putative covering reassignment, expose the selector and gate values. A higher moment estimate bounds how many cross labels pass the medium coordinates on each large support. A finite avoidance argument then shows that the eligible large coordinates must cover their remaining grid. In particular an uncovered gate vector with no active group is impossible. Counting these gate vectors forces one activating residue per group and a bijection between selector slots and large primes.

The key equality comes from weighting the numbers of extra labels across all gate vectors. A surviving label can be charged at most once. The original supply is exactly the sum of the required budgets, even after permuting the activating residues. Thus local inequalities must be equalities. Vectors with a single active group force all its ordinary labels to survive. At the support of a cross label the equality also forces that label to survive and gives singleton free sets at the participating medium primes. Each medium prime occurs. Losing an ordinary label at such a prime would leave at least two free values. The remaining selector and gate labels are forced by equality of cardinalities. This proves necessity for arbitrary deletions and reassignments.

**5. Reaching the limit.** The typed construction proves both coverage and necessity. The arithmetic supply and pinning results then yield the actual irreducible sets for every allowed allocation. The unconditional declaration `dense_rows` supplies the previous missing hypothesis. For example, fixing sufficiently small $\varepsilon$ and taking $x=\lceil k/(\alpha-\varepsilon)\rceil$ puts $k$ in the interval for every sufficiently large $k$. Letting $\varepsilon$ tend to zero gives the matching upper bound.

Consequently the excess $D(k)=|P(m(k))|-k$ satisfies both $D(k)\to\infty$ and $D(k)=o(k)$. The counting obstruction is therefore asymptotically sharp while an unbounded number of candidates must be left out.

## Exact computation for every size

The executable definition `HeightScan.answer` works for every $k\ge5$. It starts at height $k+1$, increases the height by one, and stops at the first successful height. A proved bound $12\cdot2^{k-5}$ gives finite fuel. At height $x$ it tests only size-$k$ subsets of $P(\max(12,x))$ having maximum exactly $x$. Each is tested for coverage and for irreducibility, with reassignment allowed. The proof of `exact_scan` also excludes $k<5$.

**A bound on the number of candidate sets.** For $k\ge11$, all the tested sets lie in $P(m(k))$, by monotonicity of the prime-power condition. Batches at different heights are disjoint because each set has just one maximum. Even charging for the full final batch gives

$$
\sum_{x=k+1}^{m(k)}|\mathrm{batch}(k,x)|
\le \binom{|P(m(k))|}{k}
=\binom{k+D(k)}{k}=\exp(o(k)).
$$

For any fixed real $r>0$, the binomial theorem gives
$\log\binom{k+D}k\le k/r+D\log(r+1)$.
First divide by $k$ and take the limit superior, then let $r$ grow. Lean proves that for every $\delta>0$ the batch total is eventually at most $(1+\delta)^k$. This bounds the number of distinct modulus sets passed to the expensive predicate. It gives no such runtime bound for checking residues or generating the batches. A simple closed form for $m(k)$ and a second-order equivalent for $m(k)-k/\alpha$ remain undetermined.

## An exact formula with a single sum over candidate sets

Fix $k\ge5$. Put $U=12\cdot 2^{k-5}$, a proved upper bound. The restriction to $P(U)$ in the formula below follows from a counting argument. Any occurring prime power $p^a$ divides at least $p$ moduli. To see this, take a point missed by all classes with $p^a\nmid d$ and move by their common period. Each other class hits at most one index residue modulo $p$. If the maximum modulus $x$ satisfies $x<p^a(p+1)$, all the first $p$ multiples would be needed, including $p^{a+1}$. That higher power could occur only once, a contradiction.

For each $k$-subset $A$ of $P(U)$ form $L=\operatorname{lcm}(A)$. Use this same period for $A$ and each of its deletions. With $B\subseteq A$ define

$$
T_L(B)=\sum_{Z\subseteq\{0,\ldots,L-1\}}(-1)^{|Z|}
\prod_{d\in B}\left(d-\left|\{z\bmod d:z\in Z\}\right|\right).
$$

This counts exactly the covering assignments on $B$. In the product each modulus avoids every point of $Z$. For a fixed assignment missing a set $M$ of points, the alternating sum over $Z\subseteq M$ is one when $M$ is empty and zero otherwise. Since every modulus divides $L$, coverage of this period is equivalent to coverage of all integers, including negative integers.

Call $e$ maximal in $A$ if no different member of $A$ is divisible by $e$. Set $J(A)=1$ when $T_L(A)>0$ and $T_L(A\setminus\{e\})=0$ for every maximal $e$. Set $J(A)=0$ otherwise. To justify this saving, any proper subcover extends to a cover after a single deletion $d$. Choose a maximal multiple $e$ of $d$ in $A$. If $e\ne d$, now delete $e$ and restore $d$ with the former residue of $e$ reduced modulo $d$. All points formerly covered by $e$ are still covered. Thus testing the maximal deletions suffices even with fresh assignments.

Take the integer base $b=2^{|P(U)|}+1$. Then

$$
F_k=\sum_{\substack{A\subseteq P(U)\\|A|=k}}J(A)b^{U-\max A},
\qquad
\boxed{m(k)=U-\left\lfloor\log_b F_k\right\rfloor}.
$$

The highest occupied power is $U-m(k)$ and the entire sum has fewer than $b$ nonzero terms. This precludes carries. There is at least one term by the proved witness bound. Lean evaluates the logarithm as an integer operation. No value of $m$ appears in the inputs. By `sharp_single_sum`, for each fixed $c>1/\alpha$ and all sufficiently large $k$, the upper height can be replaced by $\lfloor ck\rfloor$. No small practical cutoff is implied by this eventual result.

The second formula uses $C(x,k)$, the number of $k$-subsets of the candidate pool passing the full test with every one-member deletion. It uses the common period of the entire pool. For $x<12$ Lean uses the original pruning algorithm, and the count is zero for these $k$. Since $C(x,k)=0$ precisely when $x<m(k)$,

$$
m(k)=\sum_{x=0}^{U-1}\mathbf1_{\{C(x,k)=0\}}.
$$

The project also contains a verified bisection algorithm with direct finite assignment tests. The formulas are exact exhaustive expressions. The cost of the alternating sum alone can reach $2^L$ terms.

See the [project overview](README.md) for exact small values, references and replay instructions.
