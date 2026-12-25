# Appendix. A divisor-restricted asymptotic equivalent

Write $I(n)$ for the number of irreducible covering sets of size $n$. Let $\tau(N)$ be the number of divisors of $N$, and let $v_p(N)$ be the exponent of a prime $p$ in $N$. Define
$$
   w(N)=\sum_{p\mid N} (p-1)v_p(N).
$$
For a positive integer $N$, form the antichain $H(N)$ by starting with the singleton labels $d>1$ dividing $N$. Apply the prime-digit elimination from **ShapeFurther** in decreasing prime order, taking the highest remaining digit of a prime first. Process exactly the prime factors of $N$ with multiplicity. Put
$$
   c_n(N)=\#\{e\in H(N): |e|=n,\ \operatorname{lcm}(e)=N\}.
$$
For any integer cutoff $D\ge0$ define
$$
   A(n,D)=\sum_{\substack{N\ge1,\ w(N)\le n\\ \tau(N)>\max(n,D)}} c_n(N).
$$
All terms admit finite generation using multiplication, prime factors, divisor sets and the hypergraph transitions.

## Generating the possible periods

The table at stage zero contains $(1,0)$. To pass from stage $j-1$ to stage $j$, keep each row $(M,c)$, set $p=j-c+1$, and also include $(Mp,j)$ if $p$ is prime. Duplicate rows collapse. Thus each existing row contributes at most one new row at a step. Taking the first coordinates at stage $n$ produces the candidate periods.

Every extension adds $p-1$ to the weight, so each produced period has weight at most $n$. Conversely any product of primes of weight $j$ occurs by stage $j$, by removing one factor $p$ and using the row at stage $j-(p-1)$. The formal argument **in_table** applies this construction to a finite set of prime-digit occurrences.

For an irreducible $S$, take $N=\operatorname{lcm}(S)$. Every prime power $p^a\mid N$ with $a\ge1$ divides some member of $S$. Apply **Short.costBound** to these occurrences to get $w(N)\le |S|$. This proves **period_covered**, so the table cannot miss a needed period. Also $S\cup\{1\}$ consists of distinct divisors of $N$, whence $\tau(N)>|S|$. The test on $\tau(N)$ uses the product of the exponents plus one in each factor and is applied before constructing $H(N)$.

## Computing one fiber

Construct the allowed labels by generating the divisors from the factor list. For each occurrence of $p$ replace the current divisor set $U$ by $U\cup pU$, beginning with $\{1\}$. Remove 1 at the end. This avoids scanning an interval of length $N$.

At a digit step let the product of the unprocessed factors be $pT$. The active power is $p^{v_p(T)+1}$. Each width divides $pT$, and after the active widths have been divided by $p$, every width divides $T$. For an inactive width $d\mid pT$, the complementary factor $pT/d$ must contain $p$ since $d$ lacks the top power. Hence $d\mid T$. This is the inductive invariant in **runFactors_iff**. It permits the sparse sweep, with no loop over all integers up to $N$.

By **frontierOf_spec**, $H(N)$ consists precisely of the irreducible sets having lcm dividing $N$. Requiring equality in **fiber_spec** assigns each set to exactly one term of the sum. **divisorSum_eq** and **divisorSum_large** establish
$$
 A(n,D)=\#\bigl\{S\text{ irreducible}: |S|=n,\ \tau(\operatorname{lcm} S)>D\bigr\}.
$$
In particular **exact_divisorSum** gives $A(n,0)=I(n)$. These equalities hold for every natural $n,D$. The Lean names are in the namespace `E1189.Hyper`. The executable definition is `divisorSum n D`.

## A quantitative equivalent

Use $b(n)=$ `Layers.bank n` and the cutoff $D_n=$ `Short.cutoff Layers.bank n`. This cutoff is selected from the proven upper bound on irreducible sets having period with at most $D_n$ divisors. The theorem **F_eq** identifies $F(n)=A(n,D_n)$ with the tally from **ShortRatio**. Theorems **F_le**, **F_bound** and **F_error** give
$$
 0\le I(n)-F(n)\le \left\lfloor b(n)/2^n\right\rfloor
                \le \left\lfloor I(n)/2^n\right\rfloor .
$$
For $n\ge5$, **F_ratio** gives $1-2^{-n}\le F(n)/I(n)\le1$. Theorems **F_limit** and **total_over_F** establish both ratio limits equal to one.

This gives a relative-error bound for a restricted combinatorial sum. It does not evaluate the remaining sum as an elementary growth law, and the antichain computations may still require very large resources. The accuracy statement by itself does not quantify how many periods the cutoff discards. The general theorem **divisorSum_large** allows a separate cutoff analysis to be applied without changing the generator.


## An exact minimum with no height search

There is a second use of the same period decomposition. Form the set
$$
 \mathcal M_n=\bigcup_{\substack{N\ge1,\ w(N)\le n\\ \tau(N)>n}}
     \left\{\max e:\ e\in H(N),\ |e|=n,\ \operatorname{lcm}(e)=N\right\}.
$$
For $n\ge5$,
$$
   m(n)=\min\mathcal M_n.
$$
This is a single pass over the generated periods. It computes every attainable maximum, so the generator requires neither a predetermined height ceiling nor a sequence of height tests. For $n<5$, $\mathcal M_n$ is empty and $m(n)$ does not exist. The function `divisorMinimum` uses zero as a sentinel there.

In **HyperTable**, the theorem **periods_spec** identifies the first coordinates of the table exactly with $N>0$ satisfying $w(N)\le n$, where **charge** sums $p-1$ along the prime factor list with multiplicities. The theorem **retained_spec** verifies the extra divisor-count test, and **factors_bound** limits elimination depth to $n$ for each generated period. Branching and the number of profile edges remain separate costs. **heights_spec** proves the equality of $\mathcal M_n$ with the set of all attainable maxima. **divisorMinimum_spec** identifies its minimum with the extremum in the original formulation.

As a small check, the first coordinates of the stage-five table are $1,2,3,4,5,6,8,9,10,12,16,18,24,32$. Only $12,18,24,32$ have more than five divisors. Of those, only $24$ has more than six. The generator gives $A(5,0)=1$, $A(5,6)=0$, $A(6,0)=4$, and $A(6,8)=0$. These are evaluations of the executable definitions. The general identities and asymptotic are proved in Lean independently of the evaluations.
