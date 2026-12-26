# A local permutation lemma for interval sums

**Lemma.** Fix integers $r\ge3$, $D\ge1$. Define
$$
 b=4r+6,\qquad B=2b+2r=10r+12,\qquad C_r=B\,2^{4B+r+5}.
$$
Let R consist of h distinct integers with
$$
 h^{r-1}\ge(C_r D)^r .
$$
Each permutation $\pi$ of R has a collection $\mathcal T(\pi)$ of tests. A test forbids one prescribed sum on an interval of positions $i+1,\ldots,j$, with endpoint cuts i and j and $2\le j-i\le h-2$. A block operation permutes positions independently within the parts of **any** partition into intervals of length at most B. Here independently means an arbitrary choice of a permutation in each block, without any randomness requirement.

Assume the following conditions.

* For every permutation $\omega$, take the union of $\mathcal T(\pi)$ over all $\pi$ obtained from $\omega$ by at most r arbitrary transpositions followed by one block operation. In this union each interior cut is an endpoint of at most D tests. Count different targets on the same interval separately. There is no direct bound on the two outer cuts.
* A separate, fixed table bans labels at individual positions. It has at most $D_0$ bans at each position and for each label, where
$$
 D_0\le h/[2^{r+4}(2B+1)] .
$$

There exists a permutation $\sigma$ obeying the fixed table such that a block operation on $\sigma$ gives a permutation $\tau$ obeying the same table and passing **every** test in the union over block operations on $\sigma$. In particular $\tau$ passes $\mathcal T(\tau)$.

**Weighted form.** Give the cell at each position and label a weight in $[0,\mathrm e]$, where $\mathrm e$ is the base of natural logarithms. Require weight zero on every fixed ban and on that same label at all positions within B of the ban. Assume at most $P=h/2^{r+4}$ cells of weight below one per row and per column. In particular this permits arbitrary weights in $[1,\mathrm e]$ on all cells outside the enlarged bans. Draw a permutation with probability proportional to the product of its cell weights. If an ambient event has probability at least $0.9$, we can require the initial $\sigma$ to have positive weight and satisfy this event. Only $\sigma$ needs to satisfy the event. Thus if the cell bans are used to guarantee a further condition, it suffices to justify that guarantee starting from this event and allowing the block operation. The resulting $\tau$ obeys the original bans but need not have positive weight.

For fixed tests the first condition is just the original bound on the number of incident tests. A test on a singleton or its complement translates into a ban in the fixed table by using the total sum. If such tests vary with the order, the table must include all the required bans. The choice $D_0=D$ is allowed by the size requirement, giving $h=O_r(D^{1+1/(r-1)})$ as a sufficient threshold.

## 1. Avoiding a vector space on one block

Suppose a block has m labels, $m\ge b$, and W is a vector space of rational-valued functions on these labels containing the constants, of dimension $a\le r$. Its labels can be ordered so that the following hold.

* The indicator of every nonempty proper interval of the block of length at least two lies outside W.
* A singleton indicator belonging to W occurs only at a position strictly inside the block.

Choose a set of $a$ exceptional labels so that restriction to those coordinates is injective on W. This is possible by choosing independent columns in a matrix of basis rows. Call the other $N=m-a$ labels ordinary. There are at least $3a+6$ ordinary labels. Place the exceptional labels at fixed positions with at least two ordinary positions separating them on the circle, and with both ends of the linear block ordinary. For instance repeat the pattern ordinary, exceptional, ordinary $a$ times, and append the surplus ordinary positions. Assign the ordinary labels to their positions by a uniform permutation.

Since the constants belong to W, an indicator belongs to W exactly when its complement does. We need only exclude cyclic intervals of lengths from 2 through $m-2$ having indicators in W. Indeed a linear interval of length $m-1$ omits one of the two ordinary endpoints, whose singleton indicator is outside W by injectivity. The same observation handles the singleton assertion.

For a cyclic interval with length and complement length at least two, take it or its complement so that the number k of ordinary positions in it is at most $N/2$. This number is positive by the spacing. The fixed exceptional positions in the interval determine at most one possible set of ordinary labels for an indicator in W. Thus the chance for that interval is at most $1/\binom Nk$.

If $k=1$, only a two-position interval containing one exceptional label is possible, giving at most $2a$ intervals. For fixed $k\ge2$, choose the first ordinary position in N ways. The last ordinary position is determined. The possible addition of an exceptional position at the left gives at most $a$ additional choices over all starting positions. The right gives at most $a$ more, and including both adds at most $a$ more. The probability of any failure is therefore at most
$$
 \frac{2a}{N}+(N+3a)\sum_{k=2}^{\lfloor N/2\rfloor}\frac1{\binom Nk}
 \le\frac{2a}{N}+\frac{5(N+3a)}{N(N-1)}<1.
$$
For the middle inequality use $\binom Nk\ge\binom N3$ for $3\le k\le N/2$, with at most $(N-4)/2$ such terms. For the strict inequality, the expression is increasing in a and decreasing in N. If $a\ge3$, at $N=3a+6$ the cleared difference is $3a^2-7a>0$. If $a<3$, compare with $a=3,N=15$ since $m\ge18$. This proves both assertions.

## 2. The initial permutation and the potential failures

Enlarge each fixed cell ban to every position within B places of the specified one. The enlarged table has at most $(2B+1)D_0\le P$ bans per position and per label. Use the weighted version throughout, with weight zero on the enlarged bans and one elsewhere for the unweighted case. A permutation using only cells of weight at least one exists. In an ordering minimizing the number of cells below one, a label in any such cell could be exchanged with some other label to remove that violation, since at most $2P$ choices fail one of the two new conditions and $h>2P+1$. Sample $\sigma$ by product weight as in the statement.

Write $\mathcal U(\sigma)$ for the union of the tests over all block operations on $\sigma$. For each test in this union, consider all supports in the original positions that could supply the labels in its interval after **any** block operation on $\sigma$. We can even take every support whose membership differs from the interval only among the B positions on either side of each of its endpoint cuts. This gives at most $2^{4B}$ supports per test. Indeed no label can move more than B places. A potential failure is a test and such a support on which the original labels in $\sigma$ sum to the forbidden value. For its incident cuts use the cuts of the original test.

Consider each window of B consecutive interior cuts. Collect the indicator rows of all potential failures incident with at least one cut in that window. With positive probability **every** window has rank less than r modulo constants, over the rationals. Here rank modulo constants means the dimension of the span after quotienting by the all-ones vector.

To prove this, weight each record by the product weight of its initial permutation. A record consists of a positive-weight $\sigma$, one window, and an ordered tuple of r potential failures in that window with indicator rows independent modulo constants. Classify the positions by their r membership bits. The largest class has at least $h/2^r$ positions. The bit vectors that occur affinely span the rational r-space, since otherwise some nontrivial linear combination of the indicators would be constant. Fix r pivot positions with vectors whose differences from the largest class vector are linearly independent. Choose the largest class and pivots deterministically from the ordered rows, breaking ties by position.

Exchange the r pivot labels with labels at distinct positions in the largest class. For each exchange at least
$$
 h/2^r-2P-r\ \ge\ h/2^{r+1}
$$
choices put both exchanged labels in cells of weight at least one. The size hypotheses on h and P imply the inequality. No exchange uses any position of another exchange. The resulting output has weight at least $\mathrm e^{-2r}$ times the initial weight.

Given an output $\omega$ of these exchanges, we first count the possible windows and ordered rows with their tests. Each test was in $\mathcal U(\sigma)$ and $\sigma$ is obtainable from $\omega$ by r transpositions. Hence every such test is in the union in the first hypothesis for $\omega$. This containment is why the transpositions come before the block operation in the hypothesis. It is valid even if the tests in the tuple come from different block operations. There are at most h windows, at most BD eligible tests per window, and at most $2^{4B}$ choices of the support for each test.

For fixed choices, the original permutation and all exchanges are determined. Subtract the target sums from the sums in $\omega$ on the specified supports. The difference vector is a combination of the r independent vector differences, with coefficients the changes of the labels at the pivots. This recovers the original pivot labels. Their positions in $\omega$ identify all exchanges since the labels are distinct. In particular no assumption of independence between the choice of tests and the initial permutation is needed.

Summing over outputs, dividing by the number of choices per record and then by the total product weight of all permutations, the probability of any failing window is at most
$$
 \mathrm e^{2r}h(BD\,2^{4B})^r (2^{r+1}/h)^r
 =\frac{(C_rD)^r}{h^{r-1}}\left(\frac{\mathrm e^2}{16}\right)^r\le 2^{-r}<0.9.
$$
We can thus fix a positive-weight permutation $\sigma$ in the ambient event for which all the window bounds hold.

## 3. Selecting the blocks

Mark each interior endpoint cut of a test in $\mathcal U(\sigma)$ that fails on its own original interval in $\sigma$. Every window of B consecutive cuts has at most $2(r-1)$ such marks. Indeed the indicators of all failed ordinary intervals incident with that window span a space of dimension at most $r-1$ modulo constants. Choose a basis modulo constants from those intervals. A cut across which none of the basis rows changes cannot be an endpoint of any interval in their span modulo constants. Each basis interval has at most two endpoints.

Partition the positions into blocks of lengths in $[b,B]$ avoiding all marked cuts as interior boundaries. While at least B positions remain, choose one of the next lengths $b,b+1,\ldots,b+2r-2$ ending at an unmarked cut. These $2r-1$ options lie in a single window of B cuts and leave at least b positions. Once fewer than B remain use all of them as the last block.

## 4. Repairing the tests

For each block fix a window of B consecutive interior cuts containing every cut strictly inside it. The failed rows from that window in Section 2, together with the constants, span a space of dimension at most r. Restrict this space to the original positions of the block, interpreting these positions as labels by $\sigma$. This gives a space W as in Section 1. Choose the order in the block by that section. Doing this on every block gives a single block operation, so the resulting permutation $\tau$ obeys the original cell bans.

Suppose some test from $\mathcal U(\sigma)$ fails on $\tau$. If neither endpoint is strictly inside a block, its interval consists of whole blocks and already failed in $\sigma$. At least one of its endpoints was an interior cut, since the interval is proper. This would be a marked boundary, contrary to the partition.

Otherwise take a block with an endpoint strictly inside. The support giving the failure in $\tau$, pulled back to the original positions of $\sigma$, was among the potential failures collected for this block's window. Hence its restriction to the block has indicator in W. In the chosen order it is a nonempty proper interval of the block. If its length is at least two, Section 1 excludes it. If its length is one, the full interval of the test has length at least two and thus extends outside the block. The unique label inside must then be at a block end, which Section 1 also excludes. This contradiction proves the lemma.

## Dependence on the parameters

The block width $B=10r+12$ is linear in r. Since $\log C_r=O(r)$, one can choose $r$ of order $\sqrt{\log D}$ as D grows and obtain a sufficient threshold $D\exp(O(\sqrt{\log D}))$. In that formulation the hypothesis on the union of test collections must hold for this choice of r and its corresponding B. The fixed-table degree restriction is separate.
