# Erdős 1189 · Two coefficient sums and two binary digit counts

Let $I(k)$ count unordered sets of $k$ distinct moduli $d>1$ for which one can choose one residue per modulus to cover $\mathbb Z$, with no covering possible on any proper subset even after reassignment.

**A single deterministic formula works for two choices of pool.** Write $\Phi(V,k)$ for the expression below. The [Lean theorems](Binary1189.lean) give

$$
\begin{aligned}
\Phi(\{2,\ldots,2^k\},k)&=I(k) &&\text{for every }k\ge0,\\
0\le I(k)-\Phi(V_k,k)&\le 2^{-k}I(k) &&\text{for all sufficiently large }k.
\end{aligned}
$$

In particular $\Phi(V_k,k)/I(k)\to1$. The pool $V_k$ depends only on the prime factorization of each candidate modulus and a threshold computed from $k$. The second line controls the count directly, including the multiplicative error that a logarithmic asymptotic leaves unresolved.

## Formula

Discard any $d>2^k$ from $V$. Write $\operatorname{pop}(n)$ for the number of ones in the binary expansion of $n$. Put

$$
X=\{0,\ldots,2^k-1\},\qquad w=(k+1)^2,\qquad B=2^w.
$$

For $s=1,2$ compute

$$
C_s=\sum_{T\subseteq X}(-1)^{|T|}[t^k]
\prod_{d\in V}\left(1+t\,B^{2^{d+1}}\big(d+s-|T\bmod d|\big)\right),
$$

where $|T\bmod d|$ counts the distinct residues of elements of $T$ modulo $d$. Then

$$
\boxed{\displaystyle
\Phi(V,k)=\frac{
 \operatorname{pop}((B-1)C_1)
 -\operatorname{pop}((B-1)(C_2-C_1))
}{w}.}
$$

All arithmetic is exact. The coefficient is obtained by multiplying one linear factor at a time and keeping degrees through $k$. There is no random seed, per-set coverability test, deletion search, or high-degree interpolation. The price is the size of the integers and the $2^{2^k}$ point subsets in a literal evaluation. The expression is a combinatorial equivalent. A practical running-time bound or an elementary smooth equivalent would be a further result.

## The smaller pool

For $k\ge1$ give each pair $(p,j)$, with $p\le k+1$ prime and $0\le j\le k$, cost $p-1$ and ratio

$$
\rho_{p,j}=\frac{\log((j+2)/(j+1))}{p-1}.
$$

Take the longest prefix of cost at most $k$ in decreasing order of ratio, breaking ties by smaller prime. Stop at the first unaffordable item, and call its ratio $\lambda$. Put $h_p=\#\{j:\rho_{p,j}\ge\lambda\}$, including ties. Use the integers $d>1$ with all prime bases and exponents at most $k+1$ and

$$
\left|\{p\le k+1\text{ prime}: v_p(d)>h_p\}\right|^{32}\le k^{15}.
$$

[Grouped.membership](../Grouped/Typical1189.lean) proves that this is the pool used by the theorem. The [pool proof](../Grouped/) shows how the earlier concentration result puts all but at most $2^{-k}I(k)$ sets in this pool eventually. [Binary.finite_error](Binary1189.lean) gives the same guarantee for every $k\ge10$ using the alternative period cutoff of [Domain1189.lean](../Grouped/Domain1189.lean).

## Proof of the binary formula

For the proof, expand the coefficient and exchange the two finite sums. Set $a(S)=\sum_{d\in S}2^d$. Then

$$
 C_s=\sum_{\substack{S\subseteq V\\|S|=k}} B^{2a(S)} Z_s(S),
\qquad
 Z_s(S)=\sum_{T\subseteq X}(-1)^{|T|}
 \prod_{d\in S}(d+s-|T\bmod d|).
$$

Each modulus has $d$ residues and $s$ extra symbols that cover nothing. Inclusion-exclusion over missed points gives exactly $Z_s$ assignments covering $X$. The [window theorem](../Proof/PackedShort.lean) shows that these $2^k$ consecutive points suffice to detect a cover of all integers, even when some moduli are unused.

- $Z_1(S)>0$ exactly when $S$ admits a cover.
- $Z_2(S)-Z_1(S)>0$ exactly when some proper subset admits a cover. A new assignment uses the second unused symbol somewhere. Conversely a covering on any proper subset extends to one of the new assignments.

The [spare-symbol proof](../Moments/Spare.lean) allows a completely new assignment for every subset. Each count and the nonnegative difference are bounded by $(2^k+2)^k<B$. The distinct binary addresses $a(S)$ therefore place these numbers in disjoint blocks of $2w$ bits. Multiplication by $B-1$ keeps every block smaller than $B^2$.

For $0<z<B$,

$$
(B-1)z=B(z-1)+(B-z).
$$

The two halves $z-1$ and $B-z$ are complementary $w$-bit words, so the block contributes exactly $w$ ones. A zero block contributes none. Thus the first digit count measures all covering sets and the second measures all reducible covering sets, each with multiplicity $w$. Subtraction and division give the desired integer. Finally every irreducible $k$-set lies inside the cutoff by the [period bound](../Grouped/ArithmeticGap.lean).

## Reproducing the proof

[WordSum.lean](WordSum.lean) proves address injectivity and the coefficient expansion. [SparsePop.lean](SparsePop.lean) proves the no-carry identity using [Pure.pop_stamp](../Proof/PureDigits.lean). [MarkSupport.lean](MarkSupport.lean) proves the width bound and the difference of the two support sizes. [Binary1189.lean](Binary1189.lean) assembles the result. In the namespace `E1189.Binary` the main theorems are

| Theorem | Result |
| --- | --- |
| `formula_eq` | Exact count for any valid pool bounded by $2^k$ |
| `agrees` | Equality with the [operator formula](../Moments/) on any finite valid pool |
| `exact_all` | Equality with the [catalog count](../SecondOrder/Catalog1189.lean) at every size |
| `relative_error` | One-sided relative error at most $2^{-k}$ eventually on $V_k$ |
| `equivalent` | The ratio to the catalog count tends to one |
| `finite_error` | The alternative cutoff satisfies the error bound from $k=10$ onward |

The [clean build](lean-output.txt) records the axiom reports. The [fresh replay](kernel-replay.txt) checks the full import closure from an empty environment, including 539 local modules. The only axioms in the reports are `propext`, `Classical.choice` and `Quot.sound`. For a clean checkout with the pinned Lean 4.33.1 toolchain, start at the repository root.

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
lake env sh ../Structure/verify.sh
lake env sh ../Binary/verify.sh
python3 ../Binary/small.py
~~~

## Numerical check

[small.py](small.py) evaluates both binary digit counts on $V=\{2,\ldots,12\}$ using only the Python standard library. It finds one irreducible five-set in this pool. Since the [universal maximum](../Proof/Erdos1189.lean) is 12 at size five, this gives $I(5)=1$. It also finds six covering six-sets in the same pool, all reducible. The [other rows of the table](small-tests.txt) are also restricted to this pool.

The code uses a point reduction specific to this example. To see why it works, fix a residue assignment. If fewer than $p$ rows involve a given base-$p$ digit, choose that digit to avoid all their prescribed values while keeping every other digit fixed. Thus dropping those rows preserves coverage in both directions. In $2,\ldots,12$ the digit for 5 occurs only in 5 and 10, the digits for 7 and 11 occur once each, and the highest digits of 8 and 9 also occur only once. Removing these rows leaves the divisors of 12 greater than one. The dropped moduli have all $d+s$ choices available, while coverage by the remaining rows is tested on a period of 12. This reduces the signed sums to 4,096 point subsets. The script also compares the full and reduced windows at $k=4$. These Python checks are separate from the general Lean proof.

## Prior work and scope

[Juan Rusakiewicz Serna's 22 December 2026 manuscript](https://github.com/jrusakie/erdos-1189/blob/1d0634f03ba9b595323786302f77a6add4ec4b3b/1189.tex) already gives an exact coefficient formula with no coverability oracle. Its section on two zero tests uses inclusion-exclusion on a common period, single deletions and a polynomial that vanishes at positive counts. It also gives a refined estimate for $\log I(k)$. The [operator version](../Moments/) here uses the same broad principle of polynomial zero detection with a different choice of counts and point interval.

This version uses unused symbols, a fixed $2^k$-point interval and two digit counts to replace polynomial zero detection. The relative bound comes from restricting the pool via concentration. No priority claim follows from these differences. This AI-assisted work does not establish independent peer review or acceptance of a solution to the entire problem.
