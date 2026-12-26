# Erdős 1189 · A deterministic coefficient formula for the count

An irreducible covering set is an unordered set of distinct integers $d>1$ that admits a covering of $\mathbb Z$ by one residue class per modulus, with no covering possible on any proper subset even after all residues are reassigned. Let $I(k)$ be the number of such sets of size $k$.

**The same coefficient formula gives an exact count and a relative asymptotic.** For a finite pool $V$ of integers greater than one, define $\Phi_k(V)$ by the operator product below. For the smaller pool $V_k$ defined by prime exponents,

$$
\boxed{\displaystyle
 (1-2^{-k}) I(k)\ \le\ \Phi_k(V_k)\ \le\ I(k)
 \quad\text{for all sufficiently large } k.}
$$

Also $\Phi_k(\{2,\ldots,2^k\})=I(k)$ for every $k\ge0$. In the asymptotic, the ratio $\Phi_k(V_k)/I(k)$ tends to one. The bound is on $I(k)$ itself.

Evaluating the displayed expression requires no random seed, choice of a covering assignment, or individual coverability test on a set of moduli. All moduli enter through linear factors of one generating polynomial. The cost is very high. This is a finite combinatorial equivalent. A simple smooth asymptotic or a practical deterministic algorithm would require further work.

The [two digit-count formula](../Binary/) replaces the entire interpolation step by two binary digit counts. See also the [comparison with Juan Rusakiewicz Serna’s earlier coefficient method](../Binary/#prior-work-and-scope).

## The formula

Fix $k$, set $X=\{0,\ldots,2^k-1\}$ and $B=(2^k+2)^k$, and discard all $d>2^k$ from $V$. For weights $w=(w_d)_{d\in V}$ define

$$
E(w)=[t^k]\prod_{d\in V}(1+w_d t).
$$

For $s=1,2$ use the following linear operators on functions of the weights.

$$
\begin{aligned}
r_d(T)&=|\{x\bmod d:x\in T\}|,\\
(L_s F)(w)&=\sum_{T\subseteq X}(-1)^{|T|}
 F\left((w_d(d+s-r_d(T)))_{d\in V}\right).
\end{aligned}
$$

Write $P_B(u)=\prod_{j=1}^B (1-u/j)$. Then

$$
\boxed{\displaystyle
\Phi_k(V)=\left[\big(P_B(L_2-L_1)-P_B(L_1)\big)E\right]\!(\mathbf 1).}
$$

The 1 in a polynomial of operators denotes the identity operator. Evaluate at the all-ones vector **after** applying all the factors. Equivalently, start at $E$ and for $j=1,\ldots,B$ replace $F$ by $F-LF/j$, once with $L=L_2-L_1$ and once starting over with $L=L_1$. This is [spread](Spread1189.lean) with [elem](Symmetric1189.lean). Its inputs involve only integers, rational arithmetic and subsets of the same point interval. Already $k=5$ gives $2^{32}$ point subsets and $34^5$ factors before any simplification.

## Which moduli to use

For $k\ge1$ form a list of pairs $(p,j)$ with $p\le k+1$ prime and $0\le j\le k$. Sort by decreasing

$$\frac{\log((j+2)/(j+1))}{p-1},$$

breaking ties by smaller prime. Give each pair cost $p-1$. Stop at the first pair that would make the total cost exceed $k$. Let $h_p$ be the number of pairs of prime $p$ with ratio **at least** that of this first unaffordable pair. The comparisons can be made using integer powers.

Use the pool $V_k$ of integers $d>1$ with all prime bases and exponents at most $k+1$ and

$$
\#\{p\text{ prime}:v_p(d)>h_p\}\ \le\ \lfloor k^{15/32}\rfloor,
$$

where $h_p=0$ for $p>k+1$. As always, moduli exceeding $2^k$ may be discarded. The [pool argument](../Grouped/) explains why it retains at least the stated fraction of the count. The Lean definition generates the pool via short lists of exceptions. [Grouped.membership](../Grouped/Typical1189.lean) proves the direct criterion above.

## Why it works

For the proof only, expand $E$ as a sum of squarefree monomials $w_S=\prod_{d\in S}w_d$ over $k$-sets. Every monomial is an eigenvector for both operators, with eigenvalue

$$
Z_s(S)=\sum_{T\subseteq X}(-1)^{|T|}
\prod_{d\in S}(d+s-r_d(T)).
$$

Give modulus $d$ its $d$ possible residues and $s$ extra symbols that cover nothing. If all points in $T$ must be missed, there are exactly $d+s-r_d(T)$ choices at that modulus. By inclusion-exclusion, $Z_s$ counts the assignments covering $X$. The [finite-window theorem](../Proof/PackedShort.lean) ensures that covering these $2^k$ consecutive points suffices even when some moduli are unused. Thus

- $Z_1>0$ exactly when $S$ can cover.
- $Z_2-Z_1>0$ exactly when some proper subset can cover. A new successful assignment uses the second unused symbol at least once. Conversely, any covering on a proper subset extends to such an assignment.

Both numbers lie in $[0,B]$ and are integers. The polynomial $P_B$ is one at zero and zero on $1,\ldots,B$. Consequently $P_B(Z_2-Z_1)-P_B(Z_1)$ equals one exactly for irreducible sets. Evaluation at $\mathbf 1$ counts each surviving monomial once. In particular a set with many successful assignments has the same weight as any other irreducible set.

For the exact pool it remains to justify the cutoff. The [strict prime-factor bound](../Structure/Strict.lean) implies $\operatorname{lcm}(S)\le2^{k-1}$ for a nonempty irreducible $S$, since $p\le 2^{p-1}$. Every member divides the lcm. For the smaller pool, [agrees](Moments1189.lean) transfers the relative bound from the grouped sum, which in turn uses the earlier [concentration theorem](../Structure/).

## Verification

The entry point is [Moments1189.lean](Moments1189.lean), in the namespace `E1189.Moments`. [Catalog1189.lean](../SecondOrder/Catalog1189.lean) spells out the count over finite sets of natural numbers and the quantification over fresh assignments for each subset.

| Lean statement | Meaning |
| --- | --- |
| `expression_eq` | The rational formula counts irreducible sets on any valid bounded pool. |
| `rational_count` | Discarding moduli above the cutoff preserves the answer. |
| `exact_all` | The full pool gives the original count for every $k$. |
| `catalog_error` | The prime-based pool loses at most a $2^{-k}$ fraction eventually. |
| `catalog_limit`, `reciprocal_limit` | Both ratios converge to one. |
| `finite_error` | The alternative [period cutoff](../Grouped/) gives the relative bound for every $k\ge10$. |

The [clean build](lean-output.txt) uses Lean 4.33.1 and the [pinned project](../Proof/lakefile.toml). The [fresh kernel replay](kernel-replay.txt) checks the full import closure of `Moments1189`, including 535 local modules. These comprise 461 base modules, 44 structural modules, one catalog comparison, two modules from the sampling project, 21 [grouped-count modules](../Grouped/) and six here. The printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

To reproduce from a clean checkout, start in the repository root.

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
lake env sh ../Structure/verify.sh
lake env sh ../Moments/verify.sh
python3 ../Moments/small.py
python3 ../Moments/moments.py
~~~

The last two commands are separate numerical cross-checks. [small.py](small.py) checks the spare-symbol criterion on all 1,024 sets of size at most five drawn from $2,\ldots,12$. It also checks 192 signed sums against direct assignment counts. [moments.py](moments.py) computes global first and second moments on $V=\{2,3,4,6,12,24\}$, without listing sets of moduli. At $k=5$ the first two ordinary moments are $24$ and $576$. Since the square of the sum equals the sum of squares, only one entry is positive. Both gap moments vanish. Thus this pool contributes exactly one irreducible five-set. At $k=6$ it contributes none. See [test output](small-tests.txt). These tests exploit small examples and do not execute the full high-degree operator product.

This is AI-assisted work. [Previous comparisons with the literature](../SecondOrder/Novelty.md) concern the earlier results. Formal verification of these identities does not establish priority or settle how the problem's maintainers will classify a combinatorial asymptotic.
