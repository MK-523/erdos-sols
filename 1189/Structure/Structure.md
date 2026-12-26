# Erdős 1189 | A structural minimum and a sparse asymptotic count

**Proof supplement · December 25, 2026**

Let $S$ be a set of distinct integers $d>1$. Call it irreducible if some choice of one residue modulo each $d$ covers $\mathbb Z$ and no proper subset admits a cover, even with completely different residues. Let $I(k)$ be the number of such sets of size $k$. Let $m(k)$ be the smallest possible $\max S$. We count each set once regardless of its number of covering assignments. All logarithms are natural unless a base is shown.

## What the new Lean proofs establish

| Question | Result | Where to look |
|---|---|---|
| Exact minimum | A recurrence on prime factors gives all attainable maxima at once. The least is $m(k)$ for every $k\ge5$. For $k<5$ there are no sets. | $\texttt{Hyper.divisorMinimum\_spec}$ |
| Exact count | A finite sum of antichain sizes indexed by the lcm gives $I(k)$. | $\texttt{Hyper.exact\_divisorSum}$ |
| Finer logarithmic asymptotic | An explicit sum $A(k)$, calculated by ordering prime powers, approximates $\log I(k)$ with absolute error at most $28k(\log k)^2$ for $k\ge10$. The relative error in the logarithm is smaller than every fixed inverse power of $\log k$. | $\texttt{Results.estimate}$ and $\texttt{Results.log\_precision}$ |
| Relative asymptotic for the count | An integer cutoff gives a sum $B(k)$ with $0\le I(k)-B(k)\le 2^{-k}I(k)$ for $k\ge10$. A second sum $G(k)$ that also restricts the exponent profile satisfies the same estimate for all sufficiently large $k$. | $\texttt{Results.relative\_error}$ and $\texttt{Results.direct\_error}$ |
| Size of the reduction | Even the number of input lists used to generate the periods of $G(k)$ is $P(k)^{o(1)}$, where $P(k)$ counts all periods allowed by the prime-factor budget. | $\texttt{Results.generation\_cost}$ |

These results give a structural recurrence and a relative asymptotic reduction to a smaller combinatorial problem. The cost of solving each remaining antichain problem can still be very high. The recurrence does not simplify $m(k)$ to a scalar elementary expression. The relative equivalent is not an elementary smooth function of $k$. No conclusion about priority or acceptance by the problem's maintainers follows from a successful Lean check.

## 1. The exact structural formula

For $N>0$ define
$$
 w(N)=\sum_{p\mid N}(p-1)v_p(N),\qquad d(N)=\prod_{p\mid N}(1+v_p(N)).
$$
Write $\mathcal P_k=\{N\ge1:w(N)\le k\}$ and $P(k)=|\mathcal P_k|$. Generate these integers by starting with the pair $(1,0)$. At stage $j=1,\ldots,k$, preserve each existing pair $(M,c)$ and also insert $(Mp,j)$ if $p=j-c+1$ is prime. Discard duplicates. The first coordinates of the resulting pairs form $\mathcal P_k$.

Given $N$, start with one singleton edge for each divisor $d>1$ of $N$. The labels retain their identities throughout. Each label has an auxiliary width, initially $d$. Eliminate the primes of $N$ with multiplicity in decreasing order. When the remaining product is $pT$, the current digit is the one for $r=p^{v_p(T)+1}$.

For the current family of edges $\mathcal E$, let $D$ consist of the labels in use whose widths are divisible by $r$. Let $\mathcal E_0$ be the edges avoiding $D$. Divide all widths divisible by $r$ by $p$.

* If $|D|<p$, keep only $\mathcal E_0$.
* Otherwise form each unordered partition $\mathcal Q$ of $D$ into $p$ nonempty blocks. For $C\in\mathcal Q$ put $\mathcal E_C=\{e\in\mathcal E:\varnothing\ne e\cap D\subseteq C\}$. The child for $\mathcal Q$ has as edges the inclusion-minimal members of
$$
  \mathcal E_0\ \cup\
  \left\{\bigcup_{C\in\mathcal Q} e_C:\ e_C\in\mathcal E_C\ \text{for every }C\right\}.
$$

Finish the remaining digits separately for each child, then take the inclusion-minimal edges of the union of their answers. With no factors left the current family is returned. Denote the final family by $H(N)$. This separation of branches is necessary to preserve the same compatible assignments throughout a branch. At most $k$ digit steps occur on a path for each $N\in\mathcal P_k$. A digit with $p+t$ active labels produces at most $\binom{p+t}p p^t$ children.

Define
$$
 \mathcal C_k(N)=\{e\in H(N): |e|=k,\ \operatorname{lcm}(e)=N\},
 \qquad c_k(N)=|\mathcal C_k(N)|.
$$

Then
$$
\boxed{\displaystyle
 I(k)=\sum_{\substack{N\in\mathcal P_k\\d(N)>k}}c_k(N),\qquad
 m(k)=\min_{\substack{N\in\mathcal P_k,\ d(N)>k\\e\in\mathcal C_k(N)}}\ \max_{a\in e}a .}
$$

The count holds at every size and the minimum applies to $k\ge5$. No trial of candidate maximum heights occurs. One may tighten the weight bound to $k-1$ for positive $k$, by the strict digit budget in the supplement. The Lean implementation of the main formula uses the simpler bound $k$.

**Why it works.** The partition represents equality of the current prime digit among active labels. Any prescribed value of that digit can be lifted without changing the reduced residues. Thus, at a point of the reduced problem, either some inactive edge suffices or one compatible edge is needed in every block. This is exactly the union rule. Keeping only inclusion-minimal edges loses no possible cover. At the last step no congruence conditions remain. The antichain consequently captures minimality even against a different assignment on a proper subset. Finally each irreducible set occurs at precisely one exact lcm. The files [ShapeFurther.md](ShapeFurther.md) and [HyperLimit.md](HyperLimit.md) give the full structural argument.

## 2. A numerical approximation to the logarithm

For each prime $p\le k+1$, let $h_p$ start at zero. A new copy of $p$ costs $p-1$ and gains
$$
 a_{h_p+1}=\log\frac{h_p+2}{h_p+1}.
$$
Repeatedly choose the largest gain divided by cost, breaking ties by the smaller prime. Compare the rates exactly by cross-multiplying integer powers. At a budget $r\le k$ buy full items until the next item would exceed the budget. Write $c$ for the cost spent and $q$ for that next prime. Set
$$
 f_k(r)=\sum_p\log(h_p+1)+\frac{r-c}{q-1}a_{h_q+1},
 \qquad A(k)=\sum_{r=1}^k f_k(r).
$$
Allow at most $k+1$ copies per prime in the finite optimization. This cap cannot affect the calculation up to budget $k$. The list of full items and the next prime are obtained from integer arithmetic alone. The evaluation of $A$ uses ordinary real logarithms. The Lean proof equates this algorithm to the fractional knapsack optimum.

For every $k\ge10$ the two verified inequalities are
$$
 A(k)-28k\log k\ \le\ \log I(k)\ \le\ A(k)+25k(\log k)^2.
$$
For every fixed integer $a\ge0$, Lean also proves
$$
 \frac{|\log I(k)-A(k)|(\log k)^a}{A(k)}\longrightarrow0,
 \qquad
 \frac{|\log I(k)-A(k)|(\log k)^a}{k\sqrt{k}}\longrightarrow0.
$$

The two bounds use an ordered list of prime powers in different ways. For the lower bound the list prescribes sets of new divisors, chosen independently at each layer. For the upper bound a version of Hall's theorem with two reserved residues gives an ordering of the digits of any irreducible set. Each modulus is encoded by a prefix of the ordered digits and at most $\lfloor\log_2 k\rfloor$ additional digits. The prefix is controlled by the same fractional optimum as in the lower bound. The accompanying paper gives a detailed proof, including a written refinement using more than two reserved residues.

## 3. A relative asymptotic on a subfamily of periods

Let $D=\prod_p(1+h_p)$ for the completed greedy purchases at budget $k$ and let
$$
  h=26(\lfloor k^{1/4}\rfloor+1),\qquad L_k=\lfloor(D-1)/k^h\rfloor.
$$
Put $B(k)=\sum c_k(N)$ over $N\in\mathcal P_k$ with $d(N)>\max(k,L_k)$. This additional cutoff is equivalent to the integer test $k^h d(N)\ge D$. For $k\ge10$,
$$
  0\le I(k)-B(k)\le I(k)2^{-k},\qquad I(k)/B(k)\longrightarrow1.
$$
The point of the cutoff is asymptotic. It is often zero at small inputs. Lean proves $L_k\to\infty$ and, for every fixed nonnegative integer $a$,
$$
  \left(1-\frac{\log(L_k+1)}{f_k(k)}\right)(\log k)^a\longrightarrow0.
$$

**Why the cutoff works.** First one proves a bound at an auxiliary cutoff chosen from a completely explicit upper count and a lower product. One caps the number of options in every row of the encoding by the divisor count of the period. Concavity of the optimum shows that a loss at its endpoint forces a quadratic loss in the area under the last rows. More precisely, if $q$ is the logarithm of one plus the auxiliary cutoff and $f=f_k(k)$, then $(f-q)^2\le216 f(\log k)^2$ when $q\le f$. The bound $f\le3\sqrt k$ turns this into $f-q\le26k^{1/4}\log k$. The explicit $L_k$ is no larger than the auxiliary cutoff. This is the chain in *ShortGrowth*, *GreedyScale* and *SimpleCut*.

### A smaller index set, generated directly

Let $\lambda$ be the gain per unit cost of the next greedy item at budget $k$. For each prime $p\le k+1$ set
$$
 h_p^*=\#\{1\le j\le k+1:\ a_j/(p-1)\ge\lambda\},\quad
 \delta(N)=\sum_{p\le k+1,\ p\text{ prime}}(p-1)|v_p(N)-h_p^*|.
$$

Keep the divisor test above and also impose
$$
 \delta(N)^8\le T_k=3000000^8 k^7(\lfloor\log_2 k\rfloor+1)^{32}.
$$
Denote the sum on this smaller set of periods by $G(k)$. The new constraint has radius $O(k^{7/8}(\log k)^4)$. It is obtained by measuring the loss against the supporting slope $\lambda$, then bounding the cost of the items whose slopes are too close to $\lambda$ for a direct comparison. For all sufficiently large $k$,
$$
 0\le I(k)-G(k)\le I(k)2^{-k},\qquad \boxed{ I(k)\sim G(k). }
$$

No scan of the full period table is needed. Start from the reference exponents $h_p^*$ and change at most $2t$ entries where $t=\lfloor T_k^{1/16}\rfloor+1$. Indeed there are at most $t$ primes with $p-1\le t$. More than $t$ changes at larger primes would cost more than $t^2$. Generate the lists of pairs $(p,e)$ of length at most $2t$ from the square $\{0,\ldots,k+1\}^2$, decode, deduplicate and apply the tests. For repeated prime entries the decoder uses the largest supplied exponent. The canonical list for a desired profile uses each changed prime just once. This gives the exact same summation set as generation followed by filtering.

There are at most $((k+2)^2+1)^{2t}=\exp(O(k^{7/16}(\log k)^3))$ such lists. In contrast $P(k)$ satisfies $\log P(k)\ge\sqrt k/(16\log k)$ for $k\ge100$ by a central binomial coefficient argument and the products of subsets of small primes. The theorem *generation_cost* verifies that even the logarithm of one plus the number of lists divided by $\log P(k)$ tends to zero. This compares the outer index sets. It gives no comparable bound on the complexity inside a fiber.

## 4. Verification and remaining questions

The theorem statements in *Results.lean* and *Structure1189.lean* refer to the cardinality of the set of irreducible families over the integers and to the actual least member of the set of largest moduli. Only the conventional axioms propext, Classical.choice and Quot.sound were printed for those results. The 44 modules compiled with Lean 4.33.1 using the compiled dependencies of [the pinned project](https://github.com/MK-523/erdos-sols/tree/80c33af68de272c8aa5af5013acc12e335d2e667/1189). The [fresh kernel replay](kernel-replay.txt) for *Structure1189* passed after rebuilding all 505 project modules. The supplement entry point has a distinct name so the original module *EndToEnd* in the base remains in the dependency graph. See [reproduction instructions](README.md#reproduce).

The independent Python sweep reproduced the following rows, once for each weight budget $k$ and $k-1$. These examples illustrate the recurrence. They are not needed by the proof.

| $k$ | $I(k)$ | $m(k)$ | Greatest attainable maximum |
|---|---|---|---|
| 5 | 1 | 12 | 12 |
| 6 | 4 | 24 | 24 |
| 7 | 15 | 36 | 48 |
| 8 | 65 | 36 | 96 |

The separate [Counting.md](Counting.md) gives an analytic expansion through the first smooth correction using a quantitative prime number theorem. [SecondOrder1189.lean](../SecondOrder/SecondOrder1189.lean) proves the expansion in equation (2) using a discrete argument and a formal quantitative prime number theorem. The additional refinements in equations (1) and (10) remain written arguments. Prior work, including the leading logarithmic term and the construction by prime extensions, is cited there. Priority and community acceptance require independent review. The relative estimate still has a combinatorial main term. Finding a simpler scalar law for the minimum or a smooth relative equivalent remains an interesting further question.
