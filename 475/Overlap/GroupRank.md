# A direct group criterion using the codimension of zero-set indicators

Let $U$ be a set of $n\ge1$ distinct nonzero elements of any abelian group. Let $r$ be the rank over any field of the indicator vectors of all zero-sum subsets of $U$.

**Theorem.** If $n-r\ge256\sqrt n$, there is a permutation with no nonempty proper zero-sum interval. In particular all nonempty partial sums are distinct, as required in Graham's problem. If the total is nonzero these sums also avoid zero.

This argument does not impose a band on the heights. It is different from the [bounded integer rank criterion](Rank.md). The constants are chosen for simplicity.

## Auxiliary labels

It suffices to assign to the elements of $U$ auxiliary labels in an abelian group satisfying two properties.

* Every zero-sum subset of the original labels has auxiliary sum zero.
* There are $q\ge256\sqrt n$ elements forming a set $B$ whose auxiliary labels have distinct subset sums, including the empty sum.

For the theorem, use the vector space with coordinates indexed by $U$, modulo the linear span of all the zero-set indicators. Map each label to the class of its unit vector. These classes span the quotient, so choose $q=n-r$ linearly independent ones. This proves both properties. Alternatively one can use the original labels whenever $U$ itself contains a set of $q$ elements with distinct subset sums.

## The positions to fill

We have $q\ge65536$. Put $L=\lfloor q/256\rfloor$ and $W=L+1\le q/250$. Partition $U\setminus B$ into ordered runs of length at most $L$, each having no nonempty zero-sum interval in the original group. While there are at least $2L$ unused elements, build a run of length $L$ greedily. At each step, previously visited heights forbid at most $L$ choices and more than $L$ remain. Make the final fewer than $2L$ elements singletons. The number of runs is at most
$$
n/L+2L\le q/64
$$
using $L\ge q/257$ and $n\le q^2/65536$.

Lay out $q$ slots. Insert the runs between slots with at least three slots separating successive runs, and at least three slots before the first run and after the last. This is possible since there are at most $q/64$ runs. Fill the slots by a uniform random permutation of $B$.

An offending interval must use slots, by construction, and cannot use all slots unless it is the whole word. If it uses slots, their indices form a consecutive range $I$ of length $i$ with $1\le i<q$. All middle runs are fixed. At each end there are at most $W$ choices for how much of the neighboring run to take. For each such choice the auxiliary sum condition determines at most one possible **set** of slot labels on $I$. Ignore choices taking no outside label, since a nonempty subset of $B$ cannot have auxiliary sum zero.

For $i\le2$ at most one end can touch a run, so there are at most $W$ candidate sets for each range and at most twice the number of runs such ranges at each length. For $q-i\le2$ neither outer cut can meet a run, so each range gives at most one candidate.

## Events on permutations

For each candidate use the shorter side, namely $I$ or its complement, and write $j=\min(i,q-i)$. For $i=q/2$ use $I$. Prescribe that the $j$ positions receive their specified set of $j$ labels. Split this event into $j!$ events specifying individual assignments. An assignment event has probability $p=1/(q(q-1)\cdots(q-j+1))$. Give it weight $2^j p$. The total weight for a specified set is
$$
w_j=2^j/\binom qj.
$$
Join two assignment events whenever they use a common position or label.

The total weight through any one position or label is below $1/8$.

* For $j=1$ a given position sees at most $W+2$ candidates. A given label sees at most $q/32+2$ since it contributes at most once per range after duplicate sets are removed. Multiply by $2/q$ to get less than $0.063$ in either case.
* For $j=2$ even the total weight of all candidates is at most $(qW/32+3)9/q^2<0.002$.
* For $3\le j\le \lfloor q/2\rfloor$ there are at most $2qW^2$ candidates for each $j$. We have
  $$
  \sum_{j=3}^{\lfloor q/2\rfloor}w_j\le300/q^3.
  $$
  Indeed $w_3\le50/q^3$ and $w_4\le500/q^4$. For $j\ge4$ the maximum is at an endpoint because the ratio $2(j+1)/(q-j)$ increases. The last weight is at most $(q+1)2^{-q/2}\le500/q^4$ by the central binomial bound and $q\ge65536$. This gives a total below $0.010$.

For an event using $j$ positions and $j$ labels, the product of one minus the weights of its neighbors is therefore at least $(1-1/8)^{2j}\ge2^{-j}$. Indeed group the neighbors by one shared position or label, and apply the inequality $\prod(1-x_i)\ge1-\sum x_i$ within each group.

## Conditional avoidance

Here is the permutation argument needed in place of independence. Condition on avoiding any collection of non-neighbors of a given assignment event $E$. Then the probability of $E$ is at most its original probability $p$, whenever the conditioning event has positive probability.

To see this, start with a uniform permutation and impose the assignments of $E$ one at a time. Swap the required label into the required position. The result is uniform conditional on $E$, since at each stage all completions have the same number of preimages (one for each possible prior location of the required label among the unfixed positions). A non-neighbor already occurring cannot be destroyed. The required position is outside its positions and the required label is outside its labels, so neither swapped position is used by that non-neighbor. Thus the probability of avoiding all the specified non-neighbors conditional on $E$ is at most the unconditional avoidance probability. Bayes' formula gives the assertion.

Inductively, conditional on avoiding any collection of other events, the probability of $E$ is at most its weight. First condition on avoiding the non-neighbors in the collection, giving the bound $p$. For the remaining neighbors the denominator in conditional probability is at least the product of one minus their weights, by exposing their avoidances successively and applying the induction hypothesis to smaller conditioning sets. Thus the bound is at most $p\,2^j$ as claimed. The same chain rule gives positive probability of each avoidance condition by induction, starting at the empty set. Therefore some permutation avoids all assignment events.

Every original zero-sum interval would have auxiliary sum zero, so the construction excludes every nonempty proper one. The proof uses no assumption about the total of $U$.

## Comparison with the literature

The dissociated-set approach and insertion of simple runs into a random permutation also occur in Peiru Kuang and Yan Wang, [Graham's rearrangement conjecture in finite abelian groups](https://arxiv.org/abs/2610.34424), Theorem 1.8. Their asymptotic sufficient dimension is much smaller. The point of the argument above is an explicit, self-contained bound.

For finite abelian groups one can transfer their stronger asymptotic dimension result directly to codimension. Map $x$ to the pair consisting of $x$ itself and the class of its unit vector. The resulting set has the same zero-sum subsets, remains distinct and nonzero, and has a dissociated subset of size at least $n-r$. Work over a finite field for this lift. Rank in characteristic zero is attained over a sufficiently large finite prime field by preserving a nonzero maximal minor, and rank in positive characteristic equals the rank over the prime subfield. Thus their Theorem 1.8 gives the same conclusion for $n\ge 3$ and $n-r\ge C(\log n)^2/\log\log n$ with an unspecified absolute constant $C$.
