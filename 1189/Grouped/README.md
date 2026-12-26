# Erdős 1189 · Counting groups of interchangeable moduli

Let $I(k)$ count unordered sets of $k$ distinct integers $d>1$ for which one can choose a covering residue modulo each $d$, while no proper subset can cover $\mathbb Z$ even after reassignment.

For a finite pool $V$ of allowed moduli, let $G(V,k)$ be the weighted sum below. It counts each irreducible $k$-set in $V$ exactly once. For the explicit pool $V_k$ of prime exponents below, the main result is

$$
0\le I(k)-G(V_k,k)\le 2^{-k} I(k)
\qquad\text{for all sufficiently large }k.
$$

The [global coefficient formula](../Moments/) gives the same integer using only weighted products and sums over points in a fixed interval. This page explains a different way of computing it that groups many sets into a single test. Both formulas are deterministic.

## The pool

For each prime $p\le k+1$ and each $j=0,\ldots,k$, an item costs $p-1$ and has value $\log((j+2)/(j+1))$. Order by decreasing value per unit cost. Break ties by taking the smaller prime first. Starting with budget $k$, buy the longest affordable prefix. Stop at the first item that does not fit. Let $\lambda$ be its value per unit cost. Let $h_p$ count **all** levels of prime $p$ whose ratio is at least $\lambda$, including ties. This rule is for $k\ge1$. Set $V_0=\varnothing$ for convenience.

The pool $V_k$ consists of the $d>1$ whose prime bases and exponents are all at most $k+1$ and which satisfy

$$
\left|\{p\le k+1\text{ prime}:v_p(d)>h_p\}\right|^{32}\le k^{15}.
$$

This tests one modulus at a time. For example, comparing the item $(p,j)$ with the boundary item $(q,i)$ uses the integer inequality $(i+2)^{p-1}(j+1)^{q-1}\le(j+2)^{q-1}(i+1)^{p-1}$. The equivalence with the Lean definition is [membership](Typical1189.lean), using [BoxMember.lean](BoxMember.lean) and [ProfileInteger.lean](../Structure/ProfileInteger.lean).

Write $f(k)$ for the value of the prefix plus the fraction of the next item affordable with the leftover budget. For every fixed integer $a\ge0$, [typical_precision](Typical1189.lean) gives

$$
\left(\frac{\log(|V_k|+1)}{f(k)}-1\right)(\log k)^a\longrightarrow0.
$$

The relative bound for $I(k)$ uses a separate argument. The [earlier concentration theorem](../Structure/Structure.md) counts sets with certain periods and loses at most $2^{-k}I(k)$ eventually. Each of those periods is generated from a prime exponent template by replacing at most `Direct.budget k` entries. [PowerAllowance.lean](PowerAllowance.lean) shows that this number is eventually at most $\lfloor k^{15/32}\rfloor$. All divisors greater than one of those periods lie in $V_k$. Counting all irreducible sets in this pool can only increase that earlier lower bound, and their number is at most $I(k)$. This proves the stated error directly on the count.

Two other choices are useful.

- Taking all divisors greater than one of the positive integers $N$ with $\sum_p(p-1)v_p(N)\le k$ gives $I(k)$ for **every** $k$ by [exact_all](Domain1189.lean).
- Taking the union of the divisor lists for the [earlier explicit cutoff](../Structure/Structure.md) gives the same relative error bound for **every** $k\ge10$ by [finite_error](Typical1189.lean). This range has not been proved for $V_k$.

## The weighted sum

Put $b=\lfloor\sqrt{k}\rfloor+1$. A modulus $d$ fixes digit $(p,j)$ if $p^{j+1}\mid d$, with $j$ starting at zero. Each digit has $p$ possible values. Divide the digits appearing in $V$ into $A$ for $p\ge b$ and $B$ for $p<b$. Denote the digits of $d$ in these two sets by $J(d)$ and $D(d)$ respectively.

Partition $V$ into $X=\{d:|J(d)|\le1\}$ and $Y=V\setminus X$. For each $L\subseteq X$ with $|L|\le k$, take $t=k-|L|$ and use the following rule.

1. For $i=(p_i,j)\in A$, put $L_i=\{d\in L:J(d)=\{i\}\}$ and $g_i=|L_i|$. Call $i$ heavy if $g_i>p_i-b$. If $t>0$ and no digit is heavy, this entire contribution is zero.
2. If there is a unique heavy $i$, form $U\subseteq B$ of those $v$ for which
   $$|\{d\in L_i:v\in D(d)\}|>2(g_i-(p_i-b)).$$
   In every other case set $U=\varnothing$.
3. Group $Y$ into classes $C$ by the pair $(J(d),D(d)\setminus U)$. If $U$ is empty use singleton classes.
4. For each vector $0\le r_C\le |C|$ with $\sum_C r_C=t$, let $R$ be $L$ together with the $r_C$ smallest elements of each class. Add
   $$\operatorname{score}(R)\prod_C\binom{|C|}{r_C}.$$

Summing these contributions over $L$ gives $G(V,k)$. The definitions are in [PivotRows.lean](PivotRows.lean), [Histogram.lean](Histogram.lean) and [GroupedCount.lean](GroupedCount.lean).

## Why the grouping works

Fix a covering assignment on any subfamily, so some rows may already have been deleted. Take a word on $B$ missed by the surviving rows with $J(d)=\varnothing$. Among the other surviving rows, those matching this word on $B$ must cover the entire product on $A$.

Suppose at most $p_i-b$ matching singleton rows use each $i$. At every coordinate at least $b$ values then avoid these singletons. Restrict to $b$ such values at each coordinate. Each row from $Y$ hits at most a fraction $1/b^2$ of that product. There are at most $k<b^2$ rows, a contradiction. This also proves the early zero rule, since in an irreducible family the rows with $J(d)=\varnothing$ cannot cover alone when $t>0$.

With a unique heavy $i$, more than $p_i-b$ rows from $L_i$ must match each missed word. For any two missed words at most $2(g_i-(p_i-b))$ of the $g_i$ rows fail to match both, including deleted rows. For any $v\in U$ at least one surviving row fixing $v$ matches both words, forcing their values at $v$ to agree. Thus the values on $U$ are common to all missed words.

Replace the selected rows from $Y$ by others with the same keys, matching them bijectively within each class. Preserve their assigned digits outside $U$ and set any new digits in $U$ to those common values. If there were no missed words the rows with $J(d)=\varnothing$ already covered. The argument works in either direction and after any deletions. This is essential for testing minimality with fresh residues. [AnchorBarrier.lean](AnchorBarrier.lean) proves the product argument and [AnchorInteger.lean](AnchorInteger.lean) transfers it to integers by the Chinese remainder theorem.

## Scoring one representative

For $N=\operatorname{lcm}R$, set $K=2^{|R|-1}$ with the exponent truncated below at zero. If $N>K$ the score is zero by [period_bound](ArithmeticGap.lean). Otherwise use $P=\{0,\ldots,N-1\}$ and

$$
\begin{aligned}
W_0(S,P)&=\mathbf 1_{P=\varnothing},\\
W_{r+1}(S,P)&=\sum_{d\in S}W_r(S\setminus\{d\},
  \{x\in P:x\not\equiv\min P\pmod d\}).
\end{aligned}
$$

An empty remaining set stays empty. For $r\le |R|$, $W_r(R,P)>0$ precisely when some subfamily of size at most $r$ can cover. The least remaining point has to be covered by some unused modulus, and that choice forces its residue. A shorter successful word can be extended arbitrarily. With $k=|R|$, the score is

$$\min(1,W_k(R,P))-\min(1,W_{\max(k-1,0)}(R,P)).$$

This still computes coverability once per record. The [coefficient method](../Moments/) eliminates this step at significant computational cost.

## A positive example

Take $k=63$ and the following 52 fixed moduli.

- $2^i$ for $1\le i\le20$
- $3,6,9,18,27,54,5,10,15,20,7,14,21,28,35,42$
- $2^{20}\cdot17d$ for $d\mid945$

Choose any 11 of the 21 moduli $176715\cdot 2^i$ for $0\le i\le20$. The upper digits have bases 11 and 17. Only 17 is heavy, with $g=16$, and all 20 binary digits are in $U$ since $16>2(16-(17-8))$. [Example63.lean](Example63.lean) proves one initial cover irreducible by a chain construction, then proves the entire class irreducible. The specified pool and fixed part give **one record of weight $\binom{21}{11}=352716$**. This is a contribution to $I(63)$.

## Cost and verification

[RecordBound.lean](RecordBound.lean) proves that merging even one pair in $Y$ saves at least $\binom{|Y|-2}{t-1}$ records compared with listing every $t$-subset when $t>0$. [PackedCensus.lean](PackedCensus.lean) further restricts the sum to records reached by the [packed codes](../Relative/). Every positive set occurs, and the weights count sets independently of how many codes represent them. The number of evaluated records is at most $I(k)\exp(53k(\log k)^2)$ for $k\ge10$ and eventually at most $I(k)^{1+\varepsilon}$ for each fixed $\varepsilon>0$. This gives no fixed power saving in running time.

[Grouped1189.lean](Grouped1189.lean) contains the final comparison with the [catalog definition](../SecondOrder/Catalog1189.lean). See the [build log](lean-output.txt) and the [combined kernel replay](../Moments/kernel-replay.txt). From the repository root run

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
lake env sh ../Structure/verify.sh
lake env sh ../Grouped/verify.sh
~~~

Use `lake env sh ../Moments/verify.sh` as the last command to check both supplements together.
