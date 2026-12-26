# Erdős 475 at one fifth of the field

**Theorem.** Let A be a set of n distinct nonzero elements of a prime field of order p. If
$$
 \boxed{p\ge5n,\qquad \log n\ge10^{1600},}
$$
there is an ordering in which all partial sums including the initial zero are distinct, except for the final return to zero when the total is zero. All logarithms are natural.

This is an explicit sufficient condition with an extremely large cutoff. It does not resolve [Erdős problem 475](https://www.erdosproblems.com/475) for all primes. The qualitative results of [Pham and Sauermann](https://arxiv.org/abs/2602.15797) with earlier work, and [Kuang and Wang](https://arxiv.org/abs/2612.02209), already settle the original nonempty-prefix question for sufficiently large primes or sufficiently large sets. No claim of priority is intended.

We use the local ordering lemma of Flow.md and the one-point estimate from Sections 2 and 3 of Erdos475-Adjacent-Swaps.md. We include the outer random partition argument here, since both the weights in its comparison estimate and the test for bad sets change significantly.

## 1. Setup

Set $u=\log n$, $r=\lceil10^{22}u\rceil$, $L=12r$ and $q=\lfloor n/(6r)\rfloor$. We will use
$$
 L\le10^{24}u,\qquad 10^{1310}L^{20}/\sqrt n<10^{-100}. \tag{1}
$$
For the second bound substitute the first, take logs and use $u\ge10^{1600}$.

Let $x_1,\ldots,x_n$ be a uniform permutation of A. Denote the sum at a set of positions U by $X(U)$, and the ordinary prefix sums including zero by $v_j$. Cut j follows step j. Use the windows
$$
 C_0=\{0\},\qquad C_i=[6ri,6ri+\lfloor r/10^5\rfloor]\quad(0<i<q),\qquad C_q=\{n\}.
$$
A candidate interval $I=(l,l+M]$ uses cuts in successive windows. We have $5r\le M\le L$ and there are at most nL candidates. A partition will use one cut in each window.

## 2. Weighted simultaneous comparison

Fix any interval $I=(l,l+M]$ with $M\le L$. Fix $t\ge1$ nonempty proper subsets $U_i$ of I whose indicator vectors are independent modulo constants on I over the prime field. In particular $t<M$. Compare
$$
 v_l+X(U_i)=v_j+X(T).
$$
An outside option on the right uses a cut j outside the open interval of cuts $(l,l+M)$ and a subset T disjoint from I in the next L positions after j. The empty subset is allowed. All option data are specified independently of the labels.

Designate h of the rows as representatives. Each representative has its own list of options with nonnegative weights of sum at most W. At each j, counting 0 and n together, there are at most $L+2$ entries per list, each of weight at most $10^{1302}$. Each of the other $d=t-h$ rows is attached to one specified representative. It must have that representative's starting cut and its option is determined once the representatives have been chosen. Some tuples may be disallowed. Assign each tuple the product of its representative weights.

The sum over allowed tuples of their weights times the probabilities of the simultaneous comparisons is at most
$$
 (2/n)^d(W/p+Z)^h,\qquad Z=10^{1306}L^4/\sqrt n. \tag{2}
$$

**Proof.** First fix the choices. Adjoin the known total equation to the t rows. Independence follows by restricting to I modulo constants and then using the nonzero total row. Place the $h+1$ named cuts consisting of l and the representative starts around the circle of step positions, identifying n with 0, retaining repeated names and breaking ties deterministically. In every gap of length a mark the first $\min(a,L)$ positions local. Every active position of I or of a set T is local, since it is within L steps after a marked cut. The nonempty remaining part of each gap forms a group with identical columns of the equation matrix. If there are g groups their total size N exceeds $0.99n$ by (1).

The g group columns are independent. Set all local variables to zero in the homogeneous equations, treating group sums as variables. The representative equations force all marked heights to agree, and the total is zero. Every gap sum is therefore zero, also across the origin. Extend the group columns to a basis by $t+1-g$ local columns and expose all other local labels. The equations fix the selected individual labels and all group sums. Each individual prescription costs at most $1/N\le2/n$ because the labels are distinct. This accounts for d extra rows and one factor per gap of length at most L.

The remaining labels, before testing the group sums, are uniformly ordered. Keep a largest group to the end. When exposing a group of b positions from R remaining labels we have $R-b\ge N/(h+1)>10^6$. The one-point estimate from Erdos475-Adjacent-Swaps.md gives
$$
 1/p+1.5/\sqrt{Rb(R-b)}\le1/p+2L/(n\sqrt b).
$$
The last sum is automatic. Thus besides $(2/n)^d$ we may bound by a product over all but a largest gap of terms $1/p+f(a)$, where
$$
 f(a)=2/n\quad(a\le L),\qquad f(a)=2L/(n\sqrt{a-L})\quad(a>L).
$$

Expand this product. Any b retained error edges form a directed forest on the $h+1$ names, since deleting a largest gap leaves a path. There are at most $(2L^2)^b$ possible forests, each used at most once for any assignment. The length of an edge is the directed distance, with zero for coincident cuts. This convention is valid even when all names coincide, since the full turn is then the deleted gap. Drop the other ordering restrictions, root the component containing l at l and each other component at some name. Sum from leaves towards roots. At a fixed parent position either edge direction has cost at most
$$
 10^{1302}(L+2)\left(2(L+1)/n+(2L/n)\sum_{j=1}^{n}j^{-1/2}\right)
 \le 10^{1303}L^2/\sqrt n.
$$
The $h-b$ free roots each cost at most W. Including the factor $p^{-(h-b)}$ bounds the expansion by the sum over b of $(W/p)^{h-b}Z^b$, which is at most $(W/p+Z)^h$. This proves (2).

## 3. Preliminary conditions

**Clean cuts.** Call a cut in an interior window clean if its ordinary height does not occur at any other candidate boundary cut, including 0 and n. Put $\eta=1.0001$ and $H=\lfloor r/10^5\rfloor+1$. Require at least $H/\eta$ clean cuts in each interior window.

First exclude two distinct nonempty consecutive zero-sum sets of positions between the extreme cuts of a single window. Two different nonempty binary indicators are independent. Reveal all but two pivot labels **within that window**, leaving the outside labels unexposed. The probability is at most $4/n^2$ for each pair, costing at most $4L^4/n$ overall. Now at most two cuts in the window have an internal repetition.

There are at most $n/500000$ candidate boundary cuts. For j distinct cuts of an interior window test their heights against all candidate cuts outside it. Use as I in (2) the interval from one step before to one step after the window. The selected heights use proper nested prefixes independent modulo constants, by successive differences and an unused position at the end. Use all j rows as representatives with unit weights. The bound per row in (2) is at most $1/(5\cdot500000)+Z<5\cdot10^{-7}$.

Put $a=\lceil H/20000\rceil$ and $j=\lfloor H/100000\rfloor$. If at least a cuts in one window have external hits, at least $\binom aj$ choices of j witness them. Thus the failure probability over all windows is at most
$$
 n\frac{\binom Hj}{\binom aj}(5\cdot10^{-7})^j\le n(0.02)^j
$$
by $H/(a-j)\le25000$. Otherwise at least $H-2-(a-1)\ge H/\eta$ cuts remain clean in every window.

**Zero-sum segments.** Use the weights $c_E$ in Flow.md for each candidate interval. Require, after setting aside a proper nonempty zero-sum set of largest weight if any, that the remaining such sets have total weight at most $n^{-0.2}$. The sum of the weights over all nonempty proper sets is at most $M^2$. If the random total weight of zero sets is z and its largest term is y, or zero if there are none, then
$$
 z^2-\sum_{X(E)=0}c_E^2\ge z(z-y)\ge(z-y)^2.
$$
The left side is a sum over ordered distinct sets. Its expectation is at most $4M^4/n^2$ by the same two-pivot argument, exposing only within I. The total failure probability is at most $4L^5/n^{0.6}$ by Markov's inequality.

After these tests, choose independently and uniformly among the clean cuts of each interior window. The boundary heights are distinct except possibly for the two outside heights. Since $q>1$, every selected interval has nonzero total.

## 4. Assigning phases and processing the intervals

For $i=1,\ldots,245$ define
$$
 \beta_i=i/1000,\qquad B_i=\beta_i+0.001,\qquad
 K_i=\frac2{1+\sqrt{1-4B_i}},\qquad F_i=4.97\beta_i.
$$
Set $F_0=c_0=0$ and
$$
 f_i=\frac{F_i-F_{i-1}}{1.0001 K_i},\qquad c_i=c_{i-1}+f_i.
$$
We have $c_{245}>1$. Indeed $v(t)=(1+\sqrt{1-4t})/2$ is decreasing, so
$$
 c_{245}\ge\frac{4.97}{1.0001}\int_{0.002}^{0.247}v(t)\,dt>1
$$
by the antiderivative $t/2-(1-4t)^{3/2}/12$. Assign each candidate starting at l to phase i if $c_{i-1}\le l/n<c_i$.

Process the selected intervals from left to right. In the current $I=(l,l+M]$ a nonempty proper set U is forbidden if $v_l+X(U)$ hits any selected boundary height or any interior height of an earlier processed interval. Apply the global degree test of Flow.md with $\beta=\beta_i$. At each rank and in each direction with $N\ge10^{18}/2$ neighbors, the fraction of sets having more than $\beta_i N$ forbidden neighbors must be at most $N^{-200}$. If a test fails, declare failure and from that point on use independent uniform orders simply to define the rest of the experiment. Otherwise use the law from the local lemma, sampling fresh randomness conditional on the previous history.

For every history the rank costs are thus at most the deterministic $k_j$ of Flow.md, also in the uniform fallback. For an interval of phase i these weights have total at most $1.0001K_i M$. For k prescribed ranks we have joint cost at most $n^{0.05k}$. If there are no failures, no interval has a repeated vertex, because its total is nonzero and every proper nonempty zero-sum segment is excluded. Its internal vertices miss all boundaries and all earlier interiors. Its endpoints are unchanged by reordering, so the concatenation proves the conclusion.

## 5. Charging earlier intervals in the adaptive construction

Fix a candidate I in phase i and t subsets as in Section 2. The **unconditional** probability that the preliminaries pass, I is selected and all t subsets are forbidden at its turn is at most
$$
 \eta^2\left[\eta^2(F_i/5+10^{-9})\right]^t . \tag{3}
$$

To prove this, name a witness to each forbidden equality, either a selected boundary in a specified window or a proper interior rank of a specified earlier interval number. In each earlier interval named for an interior query, designate the first such occurrence a representative and its subsequent occurrences repeats. Each boundary witness is a representative. Write $d$ for the number of repeats and $h=t-d$.

For a fixed tuple of names first fix the initial labels and partition. Replace the earlier orders by independent uniform orders of positions. An interval with one query costs its own rank weight. An interval with $k\ge2$ occurrences costs at most $n^{0.05k}\le n^{0.1(k-1)}$ and we may also charge its representative weight as this is at least one. Indeed prescribe exact prefix subsets at the named ranks and begin with the last queried interval. Conditional on the preceding history its comparison applies. Drop this prescription at the stated cost and continue backwards. Sum over all prescriptions satisfying the named equalities. This proves the bound by the product of representative weights times $n^{0.1d}$ and the reference probability. Give boundary representatives weight one.

The resulting reference expression for each tuple, including the weights, depends on the partition only through I and the cuts specifying its witnesses. The lengths and starting cuts of named intervals determine their rank costs and phases. Invalid ranks contribute zero. Thus at most $2+2t$ cuts are relevant. Given the labels passing the preliminary tests, each has point probabilities at most $\eta$ times uniform on its entire window. Pay $\eta^{2+2t}$, discard the preliminary tests and use a reference partition independent of the labels, retaining the requirement that I be selected. Unused cuts can be filled in independently for each tuple so the reference law is the same for all of them.

Fix a reference partition containing I and the independent reference permutations of positions. Choose the d repeat rows, their representatives and their interior ranks. There are at most $\binom td(tL)^d$ choices. The representative lists now use all boundaries and all earlier interior heights in these fixed orders. They have at most $L+2$ options at one starting cut, counting 0 and n together. The option for a repeat is determined by its representative and rank and uses the same starting cut. All options are specified independently of the labels.

The total length of intervals starting in phase a is at most $nf_a+L$ since only the last such interval can extend beyond the phase. Hence each representative list has total weight at most
$$
 W=nF_i+245\cdot3L+q+1.
$$
All individual weights meet the bound of (2). Sum (2) over the repeat choices and average over the reference data. The resulting bound is at most
$$
 \eta^{2+2t}\sum_{d=0}^t\binom td(W/p+Z)^{t-d}(2L^2 n^{-0.9})^d.
$$
Since $q\le n/(6r)$, (1) gives $W/p+Z+2L^2 n^{-0.9}\le F_i/5+10^{-9}$. This proves (3).

## 6. Amplifying the degree test near either end

Fix the candidate I, one rank and one direction with $N\ge 10^{18}/2$ neighbors. Represent the set being tested by the N-set X of positions where a move is possible. In the forward test this is its complement in I. In the reverse test it is the set itself. The neighbor at a position y in X has indicator, modulo constants, equal up to sign to $\mathbf1_X-e_y$. Call X bad if more than $\beta_i N$ such neighbors are forbidden.

Near an endpoint a single bad X would give too few comparisons for the final union bound. Instead take
$$
 l_0=\left\lceil10^{-9}M/N\right\rceil,\qquad
 t_0=\lfloor10^{-6} N\rfloor
$$
and sample $l_0$ independent uniform N-sets $X_1,\ldots,X_{l_0}$ of positions of I, independent of the construction. Require each set to have at most $10^{-6}N$ coordinates in the union of its predecessors. This union has size at most $10^{-9}M$. Conditional on all previous samples, the failure probability for this overlap requirement is at most
$$
 (3\cdot10^{-3})^{\lceil10^{-6} N\rceil}<N^{-200}/2.
$$
Indeed for each choice of that many positions in an ordered sample the probability all hit the previous union is bounded by the corresponding power of $10^{-9}$. Use the binomial bound $\binom Nj\le(eN/j)^j$. Consequently if the preliminary tests pass, I is selected and more than an $N^{-200}$ fraction of the N-sets are bad, the conditional probability of all $l_0$ samples being bad and satisfying the overlap requirements is at least $(N^{-200}/2)^{l_0}$.

Now fix samples satisfying those requirements. If all are bad, each has at least
$$
 b=\lfloor (\beta_i-10^{-6})N\rfloor+1
$$
forbidden neighbors at coordinates absent from all earlier samples. For each sample select $t_0$ such fresh witnesses. The resulting $l_0t_0$ indicators are independent modulo constants. Indeed consider the last sample in a linear relation. On its fresh coordinates all earlier rows are zero modulo constants using the representatives $\mathbf1_X-e_y$. Compare one unused fresh coordinate to each chosen one. This forces every coefficient for the last sample to vanish. Repeat backwards. This also works when $N=M$ and only one sample is used.

The witnesses can be selected in at least $\binom b{t_0}^{l_0}$ ways if all samples are bad. Count only selections on fresh coordinates throughout. There are at most $\binom N{t_0}$ such selections per sample even before requiring any neighbor to be forbidden. By (3) the expectation of their number meeting the forbidden-neighbor requirement, counting only outcomes meeting the preliminary and selection requirements, is bounded by
$$
 \binom N{t_0}^{l_0}\eta^2
 \left[\eta^2(F_i/5+10^{-9})\right]^{l_0t_0}.
$$
The binomial ratio per witness costs at most $1/(\beta_i-2\cdot10^{-6})$. Uniformly in i,
$$
 \frac{\eta^2(4.97\beta_i/5+10^{-9})}{\beta_i-2\cdot10^{-6}}<0.997
$$
by checking $\beta_i=0.001$, the largest ratio. Combining both estimates and averaging over the samples proves that the probability of a violation at this rank and direction, together with selection after the preliminary tests, is at most
$$
 2\left[2N^{200}(0.997)^{t_0}\right]^{l_0}
 \le 2\exp(-2\cdot10^{-9} N l_0)
 \le 2\exp(-2\cdot10^{-18} M).
$$
The middle inequality uses $\log(0.997)<-0.003$ and $\log 2+200\log N+0.003\le10^{-9}N$ for $N\ge5\cdot10^{17}$.

Finally there are at most $2(L+1)$ rank and direction choices per candidate. Since $M\ge 10^{22}u$ and $j=\lfloor H/100000\rfloor\ge10^{10}u$ from Section 3, all exclusions together cost at most
$$
 4L^4/n+n(0.02)^j+4L^5/n^{0.6}
 +4nL(L+1)\exp(-20000u)<1
$$
by (1). Hence a successful ordering exists. This proves the theorem.
