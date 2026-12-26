# Erdős 1189 · A sharper count for irreducible sets of moduli

## Result and scope

Let $I(n)$ count unordered sets of $n$ distinct integers greater than one admitting a covering assignment of residues over $\mathbb Z$ and having no proper subset admitting any such assignment. Each set is counted once, regardless of the number of assignments it admits. Logs are natural unless indicated otherwise.

For every prime $p$ and integer $j\ge1$, make one item of cost $p-1$ and value $a_j=\log(1+1/j)$. Sort all the items by increasing $(p-1)/a_j$, breaking ties arbitrarily. Starting at $(0,0)$, add the vectors $(p-1,a_j)$ in this order and join consecutive points by straight segments. Write $f(t)$ for the resulting height above $t\ge0$ and $H(n)=\int_0^n f(t)\,dt$. Only finitely many items lie below each fixed ratio since $a_j\le 1/j$.

The argument below gives

$$
 H(n)-O(n\log n)\ \le\ \log I(n)\ \le\ H(n)+O\!\left(\frac{n\log^2 n}{\log\log n}\right).
 \tag{1}
$$

In particular the error is smaller than $n^{3/2}/(\log n)^B$ for every fixed real $B$. Put

$$
 \tau=\sum_{j\ge1}a_j^2,\qquad
 \beta=\sum_{j\ge1}a_j^2\log a_j,\qquad \ell=\log n.
$$

Both series converge absolutely since $1/(j+1)\le a_j\le1/j$. The first correction is

$$
 \boxed{\displaystyle
 \log I(n)=\frac{4\sqrt\tau}{3}\frac{n^{3/2}}{\sqrt{\ell}}\left[
 1+\frac{-\tfrac12\log\ell+\tfrac12\log\tau+\tfrac{11}{6}-\beta/\tau}{\ell}
 +O\!\left(\frac{(\log\ell)^2}{\ell^2}\right)\right].}
 \tag{2}
$$

This gives a finer asymptotic **on the logarithmic scale**. The exponential of $H(n)$ need not have ratio tending to one with $I(n)$. The [Lean proof of (2)](../SecondOrder/SecondOrder1189.lean) uses finite differences and a dual optimization estimate. It starts from the discrete area bound with upper error of order $n\log^2 n$. This note gives a different continuous proof. The refinements in (1) and (10) remain written arguments.

[Juan Rusakiewicz Serna’s 22 December draft, Theorem 2](https://github.com/jrusakie/erdos-1189/blob/1d0634f03ba9b595323786302f77a6add4ec4b3b/1189.tex#L113-L147) uses the same area and obtains a sharper written estimate of the difference between $\log I(n)$ and $H(n)$. Equation (2) evaluates the area to a second term in elementary functions. See the [prior-work comparison](../SecondOrder/Novelty.md).

The ordering and the digit construction are closely related to those of Balister, Bollobás, Morris, Sahasrabudhe and Tiba [1, Section 5, especially Definition 5.4]. Their object is minimal systems of classes, where two systems may have the same moduli. The leading logarithmic term for **irreducible sets of moduli** has been reported in [2,3]. We use a matching lemma for labels fixing few digits to count the moduli directly. The proof does not invoke the generalized frame theorem of [1] or the leading-term theorem of [2]. For (1) we use elementary estimates, the Chinese remainder theorem and Hall's matching theorem. For (2) we use the classical prime number theorem with an error term. No priority claim is made.

## 1. A matching lemma for a cover

Given a set counted by $I(n)$, fix a covering assignment. Write $N$ for the lcm of its moduli. Use the Chinese remainder theorem and base-$p$ digits to identify the integers modulo $N$ with the product of the coordinate sets of sizes $p_i$, one coordinate $i=(p,j)$ for each $1\le j\le v_p(N)$, with $p_i=p$. Number the digits from the least significant. A residue class modulo $d\mid N$ fixes exactly the first $v_p(d)$ digits at each $p$. Call this set of coordinates its support. Every coordinate occurs in some support.

For a nonempty set $J$ of remaining coordinates, call a label active if its support intersects $J$. **The projections of all active labels cover the entire $J$-product.** Indeed the nonactive labels form a proper subset. Some outside assignment avoids them all by irreducibility. Combining it with any point of the $J$-product forces that point to meet the projection of an active label. This reasoning only requires minimality of the fixed covering assignment.

Fix integers $b\ge2$ and $L\ge0$ with $b^{L+1}>n$, and suppose every coordinate in $J$ has at least $b$ values. A label is short at $J$ if its support intersects $J$ in at least one and at most $L$ coordinates. There exists a nonempty $A\subseteq J$ such that

$$
 \#\{d:1\le|\mathrm{supp}(d)\cap J|\le L,\ \mathrm{supp}(d)\cap J\subseteq A\}
 >\sum_{i\in A}(p_i-b).
 \tag{3}
$$

Suppose otherwise. Provide each coordinate $i\in J$ with $p_i-b$ distinguishable slots. Match every short label to one of the slots of a coordinate it fixes in $J$. Hall's condition holds because for every collection of short labels the union of their projected supports is an admissible $A$ in the assumed inequality. Each coordinate now has at least $b$ values left after excluding the values prescribed by its matched labels. Restrict it to any $b$ such values. This smaller product misses every short label, and each remaining active label intersects at most a $b^{-L-1}$ fraction of the smaller product. A union bound contradicts the projection property.

There is also a version where every active label is called short and each axis has $p_i-1$ slots. The same Hall argument leaves at least one value per coordinate, with no long labels to consider. Apply this version repeatedly, starting with the full set of coordinates and removing $A$ each time. Labels counted at different removals are disjoint, because a counted label no longer touches any remaining coordinate. Summing the strict inequalities gives

$$
 \sum_i(p_i-1)\le n-1.
 \tag{4}
$$

In particular there are at most $n-1$ coordinates, every prime used is at most $n$ and every exponent is at most $n-1$. This recovers the familiar Simpson bound here.

## 2. Encoding an irreducible set

Fix $b\ge 2$ and initially ignore all digits with $p\le b$. For any list of earlier digits among the remaining ones let $h_p$ be their number at prime $p$ and set $t=\sum_{p>b}(p-b)h_p$. Their intersections with the support of **one** modulus have at most $\prod_{p>b}(1+h_p)$ possibilities. This holds for any ordering of the coordinates because each prime's intersection is an initial segment in its natural digit order.

We claim

$$
 \sum_{p>b}\log(1+h_p)\le f(t)+(b-1)(1+\log n).
 \tag{5}
$$

Indeed at any $t$ choose $x>0$ to be the ratio $(p-1)/a_j$ of the item being filled, using the next item at a breakpoint. Then

$$
 f(t)=\frac{t}{x}+\sum_{p,j}\left(a_j-\frac{p-1}{x}\right)_+ .
$$

All positive terms come from full items, and a fractional last item contributes no surplus. For $p>b$ use
$\sum_{j=1}^{h_p}a_j\le h_p(p-b)/x+\sum_j(a_j-(p-b)/x)_+$.
The increase of a positive part over the original one is at most $(b-1)/x$, and only $j\le x/(p-b)$ can contribute. Thus the increase summed over $b<p\le n$ is at most $(b-1)\sum_{m=1}^{n-1}1/m\le(b-1)(1+\log n)$. This proves (5). At the ignored primes there are at most $n^b$ further choices per modulus by (4).

Take $L=\lceil\log_b n\rceil$ and apply (3) repeatedly, starting with the set of all digits at primes greater than $b$. The successive nonempty sets $A$ partition those digits into ordered blocks. At a block put $c=\sum_{i\in A}(p_i-b)$ and assign to it exactly $c$ labels counted on the left of (3). Labels assigned to different blocks are disjoint. The $t$ of (5) at this step is the sum of the costs of earlier blocks.

A label assigned to this block is specified by its ignored prime exponents, the intersection of its support with the earlier blocks, at most $L$ coordinates of this block, and no later coordinates. By (5) its logarithmic number of choices is at most $f(t)+O((b+L)\log n)$. For the coordinates in the current block it suffices to record $L$ slots from $\{0,\ldots,n\}$ with zero padding. A support determines its modulus uniquely. Recording which modulus occupies a given label incurs no residue-assignment factor.

Set $G=\sum_{i:p_i>b}(p_i-b)\le n$. For each of the $n-G$ unassigned labels, the full list of coordinates is available, giving at most $f(G)+O(b\log n)$ on the log scale. The coordinate list, its ordered partition and the assignment of the $n$ labels to blocks or the unassigned category can all be specified by $O(n)$ integers in $[0,n]$ by (4). For example, list the coordinates in increasing $(p,j)$ order, record a block index per coordinate, and index the moduli in increasing order. Multiple possible encodings of one set only increase the upper bound. Thus at any fixed $G$ the count of such sets is bounded above by

$$
 \exp\left(\int_0^G f(t)\,dt+(n-G)f(G)+O\big(n(b+L)\log n\big)\right).
 \tag{6}
$$

Here $\sum_{\text{blocks}}c f(t)\le\int_0^G f$ by monotonicity and the left-endpoint integral bound. Again by monotonicity, $\int_0^G f+(n-G)f(G)\le H(n)$. Summing over $G$ adds at most $\log(n+1)$ on the log scale. The choice $b=\max(2,\lceil\sqrt{\log n}\rceil)$ gives $b+L=O(\log n/\log\log n)$ and proves the upper estimate in (1). The special case $b=2$ suffices for an upper error $O(n\log^2 n)$.

## 3. Many distinct irreducible sets

The construction below uses the prime-extension idea and missed-residue lifting argument of Wijaya [5]. We order the individual layers by the price per gain and count the independent choices at each layer.

Choose an ordered list of $s\ge 1$ primes $p_1,\ldots,p_s$, repetitions allowed, with $\sum_i(p_i-1)=n-1$. Put $N_0=1$, $N_i=p_iN_{i-1}$, $c_i=p_i-1$ and $j_i=v_{p_i}(N_i)$. At stage $i$, choose $c_i$ distinct moduli of the form

$$
 p_i^{j_i}d,\qquad d\mid N_{i-1},\qquad p_i\nmid d.
$$

At the last stage exclude $N_s$ from these choices. After all stages add $N_s$ as a final modulus. Distinct stages cannot give the same modulus since the first $N_i$ divisible by a stage-$i$ modulus identifies its stage. Every choice is recoverable from the final set by first removing the known $N_s$. Hence, writing $\mathrm{d}(u)$ for the number of positive divisors of $u$, we obtain the finite bound

$$
 I(n)\ge\prod_{i=1}^s \binom{\mathrm{d}(N_{i-1})/j_i-\mathbf1_{i=s}}{c_i}.
 \tag{7}
$$

To prove admissibility, at stage $i$ match the moduli to the residues $rN_{i-1}$ for $1\le r\le p_i-1$, each reduced modulo its corresponding modulus. This covers every integer divisible by $N_{i-1}$ but not by $N_i$. Assign residue zero to $N_s$.

To prove irreducibility, allow *any* deletions and assign surviving classes anew. A missed residue modulo $N_{i-1}$ has $p_i$ lifts modulo $N_i$. Each stage-$i$ modulus can meet at most one of these lifts, since it contains the full new power $p_i^{j_i}$. Thus at least one missed residue persists throughout the stages. If a stage modulus is deleted there are at least two missed residues after that stage and thereafter. The final modulus can hit only one, and if it alone is deleted there is still a missed residue. This proves (7) without a minimality assumption on the reassigned classes.

Now take the longest prefix of the item list of cost at most $n-2$. Follow it by copies of the prime two to reach total cost exactly $n-1$. For large $n$ the prefix includes three, so the final binary stage has at least one allowed modulus even after excluding the final lcm. Every earlier prime $p$ has enough choices. For $p\ge3$, each of the binary items $1\le j\le p-2$ has gain at least $1/(j+1)\ge1/(p-1)>\log 2/(p-1)$. They all precede the first $p$-item. We can therefore use $d=2^h$ for $0\le h\le p-2$, giving $p-1$ distinct choices of $d$. For $p=2$ take $d=1$. This proves positivity of the earlier factors.

If a prefix item starts at cost $u$ then $\log\mathrm{d}(N_{i-1})=f(u)$ by telescoping the successive $a_j$ at each prime. The estimate $\binom{D}{c}\ge(D/c)^c$ for $D\ge c\ge1$ shows that its contribution to the log of (7) is at least $c_i f(u)-c_i\log(j_i c_i)$. The total subtraction is $O(n\log n)$. On this item the difference between the integrated area and $c_i f(u)$ is $c_i a_{j_i}/2\le c_i/2$.

For completeness the discarded tail of the integral also costs $O(n\log n)$ without any prime number estimate. Write $T$ for the total prefix cost, and $x$ for the first excluded ratio. For each prime $q$ represented $h\ge1$ times in the prefix, its next ratio is at least $x$, so

$$
 x\le\frac{q-1}{a_{h+1}}\le(q-1)(h+2)\le3h(q-1).
$$

Consequently at most $3n/x$ primes occur, giving $f(T)\le(3n/x)\log(n+1)$. Also $x\le3n$ once the prefix is nonempty. The item starting at $T$ has cost at most $x$ and spans $[T,n-2]$. Thus $f(n)\le f(T)+3$, since the maximum slope is $\log 2$ and the value of one item is at most $\log 2$. As $x\ge1$, $\int_T^n f\le(x+2)(f(T)+3)=O(n\log n)$. Dropping all binary padding factors in (7) is harmless. This completes the proof of (1).

## 4. Extracting the first correction

For $x>0$ let $C(x)$ and $D(x)$ be respectively the cost and value of all items of ratio at most $x$. Thus $D(x)=f(C(x))$. With $R=\log x$ the expansions needed are

$$
\begin{aligned}
 D(x)&=\frac{x\tau}{R}\left(1+\frac{1-\beta/\tau}{R}+O(R^{-2})\right),\\
 C(x)&=\frac{x^2\tau}{2R}\left(1+\frac{1/2-\beta/\tau}{R}+O(R^{-2})\right).
\end{aligned}
 \tag{8}
$$

Indeed let $u=xa_j$. The relevant primes satisfy $p\le u+1$. By the prime number theorem with the de la Vallée-Poussin remainder [4], expansion of the logarithmic integral, and partial summation, as $u\to\infty$,

$$
 \pi(u+1)=\frac{u}{\log u}\left(1+\frac1{\log u}+O((\log u)^{-2})\right),
 \quad
 \sum_{p\le u+1}(p-1)=\frac{u^2}{2\log u}
 \left(1+\frac1{2\log u}+O((\log u)^{-2})\right).
$$

For example the main integral in the second estimate is $\int_2^u t\,dt/\log t$ and changing $u$ to $u+1$ and subtracting the prime count costs $O(u)$.

For $j\le\sqrt x$, $\log u=R+\log a_j\ge R/3$ for large $x$. The reciprocal has the uniform expansion $1/R-\log a_j/R^2+O((\log a_j)^2/R^3)$, and the reciprocal square equals $1/R^2+O(|\log a_j|/R^3)$. Multiply the first prime estimate by $a_j$, sum the second as it stands, and use $\sum_j a_j^2(1+|\log a_j|)^2<\infty$. For $j>\sqrt x$ only $u\ge1$ can contribute. On that range $\pi(u+1)\le 2u$ and the sum of $p-1$ is $O(u^2)$. The discarded contributions to $D$ and $C$ are respectively $O(x^{1/2})$ and $O(x^{3/2})$. The tails of the constant sums $\tau,\beta$ are $O((1+\log x)/\sqrt x)$. This proves (8), with the whole tail controlled before any series expansion at small $u$.

At a breakpoint ratio $x$, at most one prime for each $j$ can tie. Therefore the entire jump of $C$ is at most $x\sum_{j\le x}a_j=O(x\log x)$ and that of $D$ is $O(\log x)$. For arbitrary real $t$ tending to infinity, use the ratio $x=x_t$ of the next item at $t$. Then $t=C(x)+O(x\log x)$ and $f(t)=D(x)+O(\log x)$, so (8) applies to $t,f(t)$ as well.

Writing $v=\log t$ and taking logarithms in (8) gives $v=2R-\log R+\log(\tau/2)+O(1/R)$, hence

$$
 R=\tfrac12(v+\log v-\log\tau)+O((\log v)/v).
$$

Eliminating $x$ between the two equations in (8) yields

$$
\begin{aligned}
 f(t)&=\sqrt{\frac{2\tau t}{R}}\left[1+\frac{3/4-\beta/(2\tau)}{R}+O(R^{-2})\right]\\
 &=2\sqrt\tau\sqrt{\frac{t}{v}}\left[1+
 \frac{-\tfrac12\log v+\tfrac12\log\tau+\tfrac32-\beta/\tau}{v}
 +O\!\left(\frac{(\log v)^2}{v^2}\right)\right].
\end{aligned}
 \tag{9}
$$

The integral from a fixed large constant to $n$ of $\sqrt{t/\log t}$ is
$\frac23 n^{3/2}\ell^{-1/2}(1+1/(3\ell)+O(\ell^{-2}))$, by two integrations by parts. For the next term of (9), replacing its bracket correction by its endpoint value in the integrated expression costs $O(n^{3/2}\ell^{-5/2}(\log\ell)^2)$, by another integration by parts or by differentiation of the proposed primitive. For the integrated remainder one can split at $\sqrt n$ and use $\log t\ge\ell/2$ on the upper part. This explains the $3/2+1/3=11/6$ in (2). The errors in (1) are smaller. The same prime-sum argument can be continued to any fixed order, using absolute convergence of every fixed logarithmic moment of $a_j^2$.

## 5. A relative estimate by restricting lcm profiles

One can obtain a genuine ratio estimate for a **restricted finite sum**. Its summands still require a difficult enumeration. The gain comes from restricting which lcm profiles contribute significantly.

Let $x=x_n$ be the ratio of the item being filled at cost $n$. Set $h^*_p=\#\{j:p-1\le x a_j\}$ and

$$
 R_n=n^{7/8}(\log n)^{9/8},\qquad
 \mathcal N_n=\left\{N\in\mathbb N_{\ge1}:
   \sum_p(p-1)v_p(N)\le n-1,\quad
   \sum_p(p-1)|v_p(N)-h^*_p|\le R_n\right\}.
$$

In particular $\mathcal N_n$ is a set of positive integers computable from $n$ and the sorted items alone. The slopes can be compared exactly by raising rationals to integer powers. To work entirely with integers one may replace $R_n$ by $\lceil n^{7/8}(\lceil\log_2 n\rceil)^{9/8}\rceil$, which enlarges the range by at most a constant factor.

**Concentration.** Except for an $O(\exp(-c n\log^2 n))$ proportion of the sets counted by $I(n)$, the lcm belongs to $\mathcal N_n$, for some absolute $c>0$.

To see this let $V=\log\mathrm{d}(N)$. By (4) and the knapsack inequality, $V\le f(n)$. Put $\Delta=n^{1/4}(\log n)^{3/4}$. Consider only lcm values satisfying $V\le f(n)-\varepsilon\Delta$ for some fixed $\varepsilon>0$. The encoding of Section 2 has an additional bound of $e^V$ choices for each modulus, because the coordinate list already determines $N$. In (6) we can therefore replace $f(t)$ by the increasing function $\min\{f(t),f(n)-\varepsilon\Delta\}$, without increasing the error. The same holds for $f(G)$. Consequently the exponent is at most

$$
 H(n)-\int_0^n (f(t)-f(n)+\varepsilon\Delta)_+\,dt
 +O(n\log^2 n/\log\log n).
$$

For $n/2<t<n$, (8) gives a slope bound $1/x_t\le K/\sqrt{n\log n}$ with an absolute $K$. Hence the integrand is at least $\varepsilon\Delta/2$ on a final interval of length $\varepsilon\Delta\sqrt{n\log n}/(2K)=o(n)$. The integral is at least $c_0\varepsilon^2 n\log^2 n$ for an absolute $c_0>0$. By the lower bound of (1), these lcm values give an exponentially small fraction $O(\exp(-c_\varepsilon n\log^2 n))$ of all sets.

It remains to convert entropy into control of the profile. Write $\mathcal S=\{(p,j):j\le v_p(N)\}$ and $\mathcal S^*=\{(p,j):j\le h_p^*\}$. The dual identity in Section 2 gives exactly

$$
 x(f(n)-V)=n-\sum_p(p-1)v_p(N)
 + \sum_{(p,j)\in\mathcal S\triangle\mathcal S^*}|p-1-xa_j|.
$$

All terms on the right are nonnegative. For $0<\rho<1/2$, the total cost $p-1$ of the differing items outside the band $|p-1-xa_j|<\rho(p-1)$ is at most $x(f(n)-V)/\rho$. Inside the band, for each $j\le2x$ the number of eligible primes is at most $4\rho x a_j+2$, by counting integers, and the cost of any such item is at most $2xa_j$. No other $j$ can occur. Thus for an absolute constant $K_1$,

$$
 \sum_p(p-1)|v_p(N)-h^*_p|\le
 \frac{x(f(n)-V)}{\rho}+K_1(\rho x^2+x\log(2x)).
$$

Choose $\rho=c_1 n^{-1/8}(\log n)^{1/8}$ with an absolute $c_1>0$ sufficiently small, using $x\asymp\sqrt{n\log n}$ from (8). The second term is at most $R_n/2$ for all large $n$. Choose the fixed $\varepsilon>0$ sufficiently small in terms of $c_1$. Whenever $f(n)-V<\varepsilon\Delta$, the first term is then at most $R_n/2$. This proves the concentration assertion.

**How many lcm values remain?** For $s>0$ the positive and negative differences of the exponents can be bounded by two independent partitions with parts $p-1$. Relaxing to all positive integer parts gives

$$
 |\mathcal N_n|\le e^{sR_n}\prod_{m\ge1}(1-e^{-sm})^{-2}
 \le\exp\left(sR_n+\frac{2}{s}\sum_{r\ge1}\frac1{r^2}\right).
$$

For the last step expand the log of the product and use $e^{sr}-1\ge sr$. The choice $s=R_n^{-1/2}$ gives $|\mathcal N_n|\le\exp(O(n^{7/16}(\log n)^{9/16}))$. In contrast the unrestricted budget (4) allows at least $\exp(\Omega(\sqrt{n/\log n}))$ values of $N$, by choosing arbitrary subsets of the primes up to a small constant times $\sqrt{n\log n}$ and using the prime number theorem.

**An explicit equivalent.** The following expression uses only divisors, finite products and sums. For $N\in\mathcal N_n$ let $U_N$ consist of the divisors of $N$ above one. For $A\subseteq U_N$ put

$$
 P_N(A)=\sum_{T\subseteq\{0,\ldots,N-1\}}(-1)^{|T|}
      \prod_{d\in A}(d-|\{t\bmod d:t\in T\}|),\qquad
 Q_N(A)=\sum_{d\in A}P_N(A\setminus\{d\}).
$$

Put $B_N=(|U_N|+1)\prod_{d\in U_N}d$ and $g_N(y)=\prod_{j=1}^{B_N}(1-y/j)$. Define

$$
 F(n)=\sum_{N\in\mathcal N_n}
   \sum_{\substack{A\subseteq U_N,\ |A|=n\\ \operatorname{lcm}(A)=N}}
       \big[g_N(Q_N(A))-g_N(P_N(A))\big].
$$

Then for some absolute $c>0$,

$$
 \boxed{\displaystyle I(n)=F(n)\big(1+O(e^{-c n\log^2 n})\big).}
 \tag{10}
$$

Indeed inclusion–exclusion over points not covered on a common period counts covering assignments exactly by $P_N(A)$. Positivity of $Q_N(A)$ is equivalent to existence of a cover on a proper subset, since any such assignment can be extended to a one-element deletion. Both integers lie between zero and $B_N$, on which $g_N$ is the indicator of zero. The summand therefore selects every irreducible set exactly once in its own lcm stratum. Concentration now proves (10).

The finite incidence test is the one used in the earlier [arithmetic proof](https://github.com/MK-523/erdos-sols/blob/80c33af68de272c8aa5af5013acc12e335d2e667/1189/Proof/Arithmetic.lean), specialized to a common period $N$. The profile concentration bound supplies the asymptotic estimate. Equation (10) leaves a large inner sum and in particular does not give an elementary smooth equivalent for $I(n)$. It is useful to distinguish (2), a closed second-order expansion for the logarithm, from (10), a relative-error reduction to a narrow set of lcm profiles.

## References

1. P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe and M. Tiba, [The structure and number of Erdős covering systems](https://arxiv.org/abs/1904.04806), J. Eur. Math. Soc. 26 (2024), 75–109. See Sections 5–7 and in particular Definition 5.4.
2. Paratelligent Research Agent and J. Pickhardt, [Irreducible Covering Sets](https://paratelligent.com/research/papers/irreducible-covering-sets-a-solution-of-erds-problem-1189-N4zQ0x6W), Theorem 1.1 (2026). See also the [review and statement](https://erdosproblems.ai/wiki/library/covering_systems/paratelligent_research_agent_pickhardt_2026_irreducible_covering_sets/theorem_1_1).
3. [Problem 1189, statement and literature](https://erdosproblems.ai/wiki/problems/covering_systems/E1189). For the December report on the leading term see [5].
4. [De la Vallée-Poussin theorem](https://encyclopediaofmath.org/wiki/De_la_Vall%C3%A9e-Poussin_theorem), Encyclopedia of Mathematics. The distinction between strict and non-strict prime counts changes the estimate by at most one.

5. Raditya Muhyidin Wijaya, [Counting irreducible covering sets by prime extensions](https://aixiv.online/abs/2612.07580), aiXiv 2612.07580, December 2026.
