# A sufficient condition in terms of total absolute mass

Let $m,s$ be positive integers. Let $U\subset[-m-s,m]$ consist of distinct nonzero integer steps of sum $s$. Put
$$
n=|U|,\qquad k=\left\lceil\frac{\sum_{a\in U}|a|}{m}\right\rceil,
\qquad h=2^{35}(16k+2)^2.
$$

**Theorem.** If $n\ge204000\,k h$, there is an ordering with all heights, including the initial zero, distinct and in $[-m,m+s]$.

This gives a cubic sufficient bound in $k$ with no hypothesis on the sign counts, gaps, or zero-sum subsets. The constant is large. The parameter measures *absolute* mass, so small signed total $s$ alone does not place a set in this range.

The proof first shows how to order sufficiently long monotone runs with prescribed endpoints. We then build a path of few runs with enough freedom at their junctions to meet those hypotheses.

## One or two prescribed prefix sums

For a uniform random permutation of $l$ distinct positive numbers, the probability of hitting $r$ specified distinct sums at internal ranks is at most $C_r/l^r$ for
$$
r=0,1,2,\qquad C_0=1,\quad C_1=1024,\quad C_2=2^{20}.
$$
For $r=0$ the bound is understood to be $1$. The same estimates hold for translated starting points and, by reflection, for negative labels.

Induct on $r$. The assertion is immediate for $l<256$. Sort the targets and assume they are strictly between zero and the total. Hitting them determines a unique decomposition into $r+1$ nonempty blocks of prescribed positive sums. Call the largest $\lfloor l/16\rfloor$ labels the top labels.

**A block containing at least half top labels by count.** Such a block has length $j\le l/8$. For a fixed block index and length $j$, the chance that a uniformly chosen $j$-subset has this property and the prescribed sum is at most $16\cdot 2^{-j}/l$. Indeed the first $j-1$ draws without replacement must contain at least $j/2-1$ top labels. A union bound over positions costs at most $2^{j-1}16^{1-j/2}$. The last draw is forced, with conditional probability at most $1/(l-j+1)$.

For each qualifying subset, delete the block. The remaining sequence must realize the remaining $r$ block sums, with probability at most $C_{r-1}/(l-j)^{r-1}$. For any such remaining sequence there is at most one insertion cut, fixed by the total of the preceding blocks. Each chosen subset has $j!$ internal orders, and $\binom lj j!(l-j)!=l!$. Thus we can multiply the subset and remaining-sequence bounds. Summing over lengths and indices gives at most
$$
16(r+1)2^{r-1}C_{r-1}/l^r.
$$

**No such block.** Given the ordered block sets, choose a block with the most top labels, breaking ties by index. Call it the anchor. It contains at least $\lfloor l/16\rfloor/(r+1)$ top labels. In each other block mark the position nearest to the anchor, namely its last position for a block on the left or its first for one on the right. Conditional on the sets, the internal orders are independent and uniform. With probability at least $2^{-r}$ all marked labels are outside the top group.

For each of these permutations, swap each marked label with a different top label in the anchor. There are at least $(l/128)^r$ choices, since $r\le2$ and $l\ge256$. The resulting permutation and the anchor index determine the original permutation and the swaps. Read from the left up to the anchor. The first prefix strictly exceeding the first target ends at the swapped position because that replacement increased the label. Its overshoot is exactly the increase, so we recover the original label, find it uniquely in the permutation and undo the swap. Continue up to the anchor, then do the analogous procedure from the right with the corresponding suffix targets. Thus at most $(r+1)l!$ outputs with index are possible. This bounds the probability in this case by
$$
(r+1)2^r128^r/l^r.
$$
Adding the two estimates proves the claimed constants.

## Repair inside monotone runs

Consider a chain of at most $R$ nonempty runs, where each run is a set of distinct steps of one sign, possibly different signs in different runs. Their junction heights (including the initial and terminal heights, counting each shared junction once) are prescribed by the starting point and run totals. Assume all these heights are distinct. Let $h\ge2^{35}(R+1)^2$.

For a run $A$ of length $l_A$ and a specified order, write $X_i(A)$ for its height at internal rank $i$ and $Y_i(A)$ for that height if steps $i,i+1$ are swapped. Such a swap changes only height $i$. Runs of length less than $h$ are called short. Fix an order in every short run, requiring that the set of all its $X_i,Y_i$ misses every junction and the corresponding sets of all other short runs. The other runs are long.

**Repair lemma.** Under these assumptions the runs can be ordered with all heights distinct, keeping every step in its own run. If all junctions are in an interval then the whole path lies in that interval by monotonicity.

Permute the long runs independently and uniformly. For a long run of length $l$ and any height $x$, the expected counts of $X_i=x$ and of $Y_i=x$ are each at most $C_1/l$. This holds for $X$ by strict monotonicity and the one-target bound, and for $Y$ because each fixed swap preserves uniformity.

For $x\ne y$ we also have
$$
\mathbb E\sum_{i,j} \mathbf{1}_{X_i=x}
 \left(\mathbf{1}_{X_j=y}+\mathbf{1}_{Y_j=y}\right)
 \le \frac{C_3}{l^2},\qquad C_3=2C_2+2C_1.
$$
Indeed, for $i\ne j$ a swap at $j$ preserves $X_i$, so these terms are bounded by twice the two-target estimate. For $i=j$ only the $Y$ term contributes. Condition on the label sets on either side of cut $i$ giving $X_i=x$. The two labels adjacent to the cut are independent and uniform on their respective sides. Requiring their difference to equal $y-x$ costs at most $1/\max(i,l-i)\le 2/l$. Sum over $i$ using the one-target bound.

Call an equality $X_i(A)=X_j(B)$ between different runs a contact. Assign it to the shorter run $A$, breaking ties by a fixed total order. The other run $B$ is long since two short runs cannot meet. We will simultaneously swap at the ranks of assigned contacts. Forbid the following events, one event for each fixed choice of run indices and junctions, taking the union over internal ranks within that event.

1. A long run hits a junction at some $X_i$. Its probability is at most $C_1/h$.
2. Two distinct contacts assigned to $A$ with other runs $B,C$ occur at equal or neighboring ranks of $A$. Condition on $A$. There are at most $3l_A$ ordered rank pairs to consider. If $B\ne C$, each costs at most $C_1^2/(l_B l_C)$. If $B=C$, the two ranks must be distinct by monotonicity and the cost is at most $C_2/l_B^2$. Both bounds give at most $3\max(C_1^2,C_2)/h$ in total.
3. A contact with $B$ assigned at rank $i$ of $A$ has $Y_i(A)$ equal to a specified junction. This cannot occur for short $A$. Otherwise condition on $A$ and use the $X$ estimate on $B$ followed by the expected $Y$ count in $A$. This gives $C_1^2/(l_A l_B)$.
4. A contact with $B$ assigned at rank $i$ of $A$ has $Y_i(A)$ equal to some $X$ or $Y$ height of $C\ne A$. If $C=B$, conditional on $A$ the two required heights are distinct since $X_i(A)\ne Y_i(A)$. The bound is $l_A C_3/l_B^2$. If $C$ is a different long run, independence gives $2l_A C_1^2/(l_B l_C)$. If $C$ is short then $A$ is long, and its $Y$ heights have at most $2h$ fixed values to hit. As in event 3 this gives $2h C_1^2/(l_A l_B)$.

Each probability is at most $p=2^{23}/h$. Each long run occurs in at most
$$
(R+1)+3R^2+2R(R+1)+3R^2\le20(R+1)^2
$$
events. Events using disjoint long runs are independent, and each event uses at most three. Thus each event has at most $D=60(R+1)^2$ neighbors when we join events sharing a random run.

For completeness, $4p(D+1)<1$ suffices here. Put $q=1/(2(D+1))$. Then $p\le q(1-q)^D$ by Bernoulli's inequality. Inductively the probability of an event conditioned on avoidance of any set of other events is at most $q$. To see this, split the conditioning set into neighbors and non-neighbors. Conditioning on avoidance of the non-neighbors alone leaves probability at most $p$ by joint independence. If there are any neighbors, the additional denominator for avoiding them one at a time is at least $(1-q)^D$ by induction on smaller conditioning sets. The same chain rule ensures all avoidance probabilities are positive, starting from the empty set. This proves simultaneous avoidance.

Now perform all assigned swaps. Event 2 was excluded, so the swapped pairs of positions in each run are disjoint. Every old contact loses at least one of its heights. Events 1, 3 and 4 were excluded, so there are no junction collisions or new contacts. Within a run strict monotonicity persists. This proves the repair lemma.

## Constructing the runs

Return to the theorem. If at least half the labels are positive, start at $y=0$ and aim for $e=s$. Otherwise build the path backwards from $y=s$ to $e=0$ with all labels negated, and reverse it at the end. In both descriptions the allowed interval is $[e-A,e+B]$, where $A,B\ge m$. Positive labels are at most $B$ and negative magnitudes at most $A$. Indeed $(A,B)=(m+s,m)$ forward and $(m,m+s)$ backward. In both orientations there are at least $n/2$ positives.

Put
$$
T=8k,\qquad R=2T+1,\qquad w=m/1000 .
$$
Reserve $100000\,k h$ positive labels each at most $w/(2h)$. There are enough since the total absolute mass is at most $km$, so fewer than $2000\,k h$ labels exceed this size. All other labels are ordinary for this construction.

### Ordinary blocks

Make each ordinary label of magnitude greater than $m/2$ a singleton block. Pack smaller ordinary labels separately by sign, greedily starting a new block precisely when the next magnitude would make the current block exceed mass $m/2$. There are at most $2k$ large singletons and at most $4k+2$ other blocks, by pairing consecutive packed blocks of each sign and using their combined mass greater than $m/2$. Repeatedly merge two negative blocks each of mass less than $16w$ as long as possible. The merged block still has mass below $m/2$. Thus there are $t\le6k+2\le T$ ordinary blocks, each positive block of mass at most $B$, each negative one of mass at most $A$, and all but at most one negative block of mass at least $16w$.

Queue the positive blocks in any order and the negative blocks by decreasing mass. Treat each block as a separate run. Fix an arbitrary internal order in each short ordinary block. Its retained heights are its endpoints and all $X_i,Y_i$ from the repair lemma. For a long ordinary block retain only its endpoints. In either case there are at most $2h$ retained heights, at fixed offsets from the starting height.

All reserved steps between consecutive ordinary blocks will constitute a single positive run. The same rule applies to the initial and final reserved steps. These runs will be long, with no internal junction to protect even when we select their steps in multiple moves. We will have at most $2t+1\le R$ runs.

### Having many choices for a reserved move

Prepare $1+2t$ slots, one for an initial move and two for each subsequent iteration. Each slot contains $h$ fixed labels and a pool of $3h$ other labels, all drawn disjointly from the reserve. Using a slot means taking the fixed labels and any $h$ of its pool. This gives a move of mass $x\le w$. All unallocated reserve labels are called excess. Each slot is either used or discarded in sequence, with its unused labels joining the excess.

Take the fixed labels globally largest among the reserve and give them to successive slots in increasing batches of $h$. Thus the current excess is always smaller than every fixed label of a pending slot. We can arrange for each individual slot to offer more than $1000\,k h^2$ different masses, as follows.

Let $J=50000k$. Among reserve labels other than the fixed labels select a consecutive segment of $Jh$ in sorted order, leaving at least $(1+2t)h$ below and as many above it. This is possible since $J+3(1+2t)<100000k$. If the segment has diameter $d$, at least $J/2$ of its disjoint consecutive packs of size $h$ have span at most $2d/J$, since their spans sum to at most $d$. Each slot takes one such pack, plus $h$ labels from below the segment and $h$ above, with all choices disjoint.

Within the pack, sums of $h/2$ labels attain at least $h^2/4+1$ values. Starting with the first half, increment one index at a time while keeping indices strictly increasing until the last half is reached. These sums all lie in an interval of width at most $hd/J$. Choose the remaining $h/2$ pool labels initially from below, replacing them one by one by labels from above. Each replacement increases the mass by at least $d$. Taking every $(\lfloor h/J\rfloor+1)$-st state starting with the initial state gives at least $J/4$ states, since $h\ge J$. Their translates of the pack sums are disjoint. The resulting number of choices exceeds $1000\,k h^2$.

### Protecting ordinary blocks

Maintain a set $F$ of the initial height, terminal height $e$ and all retained heights of already placed ordinary blocks. Every ordinary block will have at least one reserved move just before it, and at least one just after. We require its retained heights to miss $F$ as it is placed, then add them to $F$. This gives exactly the separation needed for the repair lemma because junctions are the initial and terminal heights and the two endpoints of each ordinary block.

Before using any slot, choose its mass $x$ to protect the possible ordinary block immediately following that move. Test both possible signs of the next ordinary block, skipping empty queues. In the case where the next positive block might be inserted *before* this very move, also test the history after that insertion, updating $y,F$ and the queues for this history. The insertion itself will already be protected by the preceding move. No other alternative history is needed.

For each tested history and each candidate next block, all its retained heights, including its start, are of the form $y+x+c$ for fixed offsets $c$. Forbid any $x$ making one of them equal to an element of the corresponding $F$. There are at most
$$
2\cdot2\cdot 2h(2+2hT)<1000\,k h^2
$$
forbidden values, so a choice exists. Tests associated with an unused possibility do no harm. If another reserved move follows, the intervening height is internal to a long run, so the next move can make its own tests afresh. This argument selects $x$ before deciding which history to use, allowing the placement decision below to depend on $x$.

### Scheduling the moves inside the band

Use the initial slot. It fits because the initial height has upper clearance at least $m$. In each iteration consume exactly one ordinary block and use one or both assigned slots in order, discarding any unused slot before the next iteration. In particular each iteration ends in a slot move. Write $y$ for the height when the iteration begins. At every point, the signed mass remaining equals $e$ minus the current height.

* **If $y>e$**, take the next negative block, then a slot move. A negative block must exist by mass balance. It fits since its magnitude is at most $A$. If $y\le e+B-w$ the move after it fits immediately. Otherwise the remaining negative mass exceeds $B-w\ge999w$. Since all but at most one negative block have mass at least $16w$, the largest block has mass greater than $w$. It clears enough space.
* **If $y\le e$ and an ordinary positive block remains**, choose the first slot mass $x$ with both history tests. If $y+x\le e$, take the positive block and then this slot move. The final height is at most $e+B$ by the block bound. If $y+x>e$, take the slot move first, then the next negative block and then the second slot move. There is a negative block by mass balance after crossing $e$. The lower bound holds because the negative is taken from above $e$, and the upper bound follows from $2w\le B$.
* **If $y\le e$ and no ordinary positive remains**, write $S$ for the remaining reserve mass. If $S\le m$, the total negative mass is $y-e+S\le y-e+A$, so take the next negative block directly and then a slot move. If $S>m$, use the following procedure.

In that last case let $\tau$ be $h$ times the smallest fixed label of the first pending slot. While $S>m$ and $y+\tau\le e$, take any $h$ current excess labels and update $y,S$. The move has mass at most $\tau$, so $y$ stays at most $e$. These moves terminate as labels are consumed. Use the first slot next. If $y+\tau>e$ at loop exit, this slot moves us above $e$, so the next negative fits. Otherwise $S\le m$ at loop exit, so the negative already fitted before the slot move and still fits afterward. Take this negative and then the second slot move. Both upper bounds follow from $y\le e$ at loop exit and $2w\le B$. The negative was protected by the first slot chosen after all the excess draws.

To verify supply during the loop, let $N\ge1$ be the number of remaining negative blocks. Because $y\le e$ and there are no ordinary positives, $S$ is at least the remaining negative mass, hence at least $16w(N-1)$. While drawing excess we also have $S>1000w$. Each reserved label is at most $w/(2h)$, so there are more than $(8N+3)h$ remaining reserved labels. At most $8Nh$ belong to the two slots per remaining negative block. Thus at least $h$ excess labels survive each draw. Initially there are more than $h$ excess labels, and processing slots only adds to the excess.

After the last ordinary block, append all remaining reserve labels, reaching $e$ monotonically. This also works if there were no ordinary blocks. Since there is a slot move before the first ordinary block, between any two ordinary blocks and after the last one, the intervening reserved runs are all long. Any extra reserved junctions disappear inside them. The tests have protected every ordinary block, and all run endpoints are in the allowed band. Apply the repair lemma and reverse the construction if we worked backwards. This proves the theorem.
