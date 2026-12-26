# A direct abelian-group consequence of the maximum-size argument

Let $U$ be a set of $n$ distinct nonzero elements of an abelian group. Let $H$ be the maximum size of a zero-sum subset. If $H=0$ any order works. Otherwise decompose a maximum such set into minimal nonempty zero-sum pieces, called cycles below. Write $Q_1,Q_2$ for the two largest cycle sizes, counting with multiplicity and using $Q_2=0$ if there is only one cycle.

**Proposition.** If
$$
 n\ge 3H-Q_1-Q_2+1 ,
$$
there is an ordering with all partial sums distinct, including zero. In particular $n\ge3H$ suffices without knowing the decomposition. There is no height restriction here. For the prime cyclic group this directly implies the requested distinctness of nonempty sums.

Let $T$ be the complement of the chosen maximum set, so $T$ is zero-sum-free. As in [Linear.md](Linear.md), a zero interval meeting exactly one cycle of size $q$ can have length at most $q$. Also, a zero interval meeting two or more cycles is impossible if we put at least $q_i+q_{i+1}-1$ labels of $T$ between consecutive cycle blocks of sizes $q_i,q_{i+1}$. In fact if its first and last cycles have sizes $q_i,q_j$, then the interval contains at least $q_i+q_j-1$ labels of $T$ from the intervening gaps, as well as at least one label from each end cycle. Cancel intermediate cycles and adjoin every cycle other than these two to contradict maximality.

## One label per cycle

Each cycle $C$ can be made into a simple block with **any** single extra label $x\in T$. Choose $u\in C$ different from $-x$ and use
$$
 P,\quad x,\quad u,
$$
where $P$ orders $C\setminus\{u\}$. Its path from zero to $-u$ is automatically simple by minimality. We just need it to miss $x-u$ and $x$, the two final vertices. Its endpoints miss both by the choices and disjointness.

To obtain this order, repeatedly choose the last label among those still available so the sum after deletion misses both values. With three or more labels at most two choices fail. With two, the surviving singleton cannot equal $x$, so at least one choice works. This proves the block assertion.

## Filling the gaps

If there are $r\ge2$ cycles, put those of sizes $Q_1,Q_2$ at the two ends and order the others arbitrarily. Build the blocks using $r$ distinct labels of $T$. Each gap between blocks of sizes $q_i,q_{i+1}$ is to have a left part of $q_i-1$ labels and a right part of $q_{i+1}-1$ labels, with at least one further label separating those parts. The total number of labels of $T$ needed is
$$
 r+\sum_{i=1}^{r-1}(q_i+q_{i+1}-1)=2H-Q_1-Q_2+1 .
$$
This is at most $n-H$ by hypothesis. For a single cycle make one block and append one part of $Q_1-1$ labels followed by at least one extra, costing $Q_1+1$ labels of $T$, as allowed.

Build each part outwards from its block, in any order of parts, using the common supply of unused $T$ labels. When growing leftwards use the reversed block and the outward list as a word in reverse order. These tests use only relative sums in the group. At step $d$ in a part belonging to a cycle of size $q$, avoid a return to any of the $q-d$ nearest internal block vertices. Each vertex excludes at most one label, and we still have at least $q-d+1$ choices, counting the extra label held in the budget. This protects every possible interval of length at most $q$ extending out of that block.

Finally distribute the unused labels, putting at least one in each central gap, or at the end in the single-cycle case. A zero interval using any cycle is ruled out by the block construction, the outward tests and localization. One using none is impossible by the choice of $T$. This proves the proposition.

## Finite checks

[Group.js](Group.js) computes a largest zero-sum subset by subset dynamic programming, then splits it into minimal cycles. It scans every nonempty subset of nonzero residues for cyclic groups of orders 2 through 17, including composite orders. It applies the proposition for the selected decomposition whenever the size condition holds. It checks the output permutation and all vertices directly.

Of 131,054 input subsets, 4,812 were zero-sum-free. Another 2,436 passed the size test with one cycle, including 2,316 at the bound. No decomposition chosen in this small scan exercised the multiple-cycle branch within the stated range. A separate 120 constructed tests using one to twelve disjoint pairs cover the larger configurations. The decomposition is certified in these tests by reduction modulo a divisor of the group order. Run `node Group.js` to reproduce [group.log](group.log).
