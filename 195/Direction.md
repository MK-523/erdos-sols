# Choosing the direction of every possible exception

Here is a strengthening in a different direction from [the two-against-two construction](README.md). A positive step means the values are increasing in occurrence order.

**Theorem.** Assign either sign independently to every residue class modulo every power of two, including the class modulo one. Fix $K\ge0$. There is an enumeration of $\mathbb Z$ such that every ordered four-term progression of step $h$ and first term $a$ satisfies all of the following.

* Its sign is the assigned sign of the class of $a$ modulo $q=2^{\nu_2(h)}$.
* We have $2^K\mid h$, but $|h|$ is never a power of two.
* The set of possible absolute steps meets every interval of length $N$ in $O(N/\log N)$ points. Each fixed valuation occurs only finitely often.

Moreover, a choice of cutoffs gives all these properties **with no ordered five-term progression**. In particular, assigning minus everywhere avoids every increasing four-term progression and every decreasing five-term progression at once. The question of avoiding both directions at length four remains.

## The two rules

Use the [explicit construction](Explicit.md), with one modification at inactive nodes. At an inactive node $U$ in a given block, call the direction from the current side toward the other side *inward* and its opposite *outward*. These directions are decreasing and increasing on the nonnegative side, respectively, and increasing and decreasing on the negative side.

1. If the assigned sign is inward, use the previous rule. Favor the old point's child if there is one old point, otherwise the child nearest the cut on the current side. Upon activation reverse the preference for the current side.
2. If the assigned sign is outward, favor the child of the **farthest** representative of $U$ on this side within the block cutoff. If there is no such representative use either preference. Upon activation keep this preference for the current side.

In both cases the permanent preference for the opposite side is opposite to that for the current side. Activity and cutoffs are defined using the old bound $M$ and modulus $Q$ as before. Every inactive $U$ lies inside one residue modulo $Q$ and therefore has a single cutoff on this side. Every point through that cutoff on this side is old or in the block.

## Verification at length four

Let $i$ be the block of $b$ in an ordered occurrence $a,b,c,d$. The separating node $U$ must be inactive at the start of $i$. The active-node argument in the main proof uses only saturation and permanently opposite preferences. Also, the case of $a,b,c$ on one side and $d$ on the other is impossible by coverage and three-term avoidance within a block, irrespective of the choice of rule.

Under rule 1 the main proof applies unchanged at $U$. It leaves only a two-against-two crossing, with $a,b$ in block $i$ and $c,d$ in block $i+1$. Its step is inward. A step of magnitude $q$ is excluded by the nearest-representative argument in [Refinements](Refinements.md). Every previous visit to this residue on a given side covered an initial magnitude interval, as required by that argument.

Under rule 2 a two-against-two crossing is impossible. The first pair would be in block $i$ and the second in block $i+1$, whose comparison is opposite. Thus $b,c,d$ are all on the current side. Three-term avoidance gives $d$ outside block $i$. In particular $|d|$ exceeds the common cutoff in $U$, whereas $|b|$ does not. This forces the outward direction. Coverage puts $d$ in block $i+2$.

If $|h|=q$ and $c$ is in the current block, then $c$ is the last representative through the cutoff, since $d$ is the very next one. The preference puts $c$ before $b$. If $c$ is outside the current block, $b$ is the last representative. In block $i+2$, both $c,d$ occur and the preference puts $d$ before $c$. Both cases are contradictions.

These arguments allow arbitrary mixtures of the two rules because all four terms use the same separating node. In every surviving case $q\ge Q$ and $|h|\le |a|+|b|\le2M'$ with $\log M'=O(Q)$. The counting proof in the explicit construction applies. The node is active after block $i$, proving the finiteness assertion.

## An aligned cutoff that also excludes length five

For each rank $r$ of a residue modulo $Q$, take $P_r$ to be the least power of two at least $16^{Q-r}M$. If there is one old integer $z$ in that residue, place the outer endpoint of its covered ray at $z+\sigma P_r$, where $\sigma=1$ on the nonnegative side and $\sigma=-1$ on the negative side. Use the magnitude of that endpoint as the cutoff. With no old integer, use cutoff $P_r$. Thus every cutoff is between $P_r-M$ and $P_r+M$.

The successive $P_r$ decrease by a factor of sixteen. All cutoffs exceed $5M$, and any earlier cutoff exceeds twice any later one plus $M$. Take $M'=4\cdot16^Q M$ as the new bound. The saturation and size estimates used above are unchanged.

Suppose $a,b,c,d,e$ is an ordered five-term progression. The two overlapping quadruples use the same separating node. Since the node is active after the block of $b$, the block of $c$ must be the block of $b$ as well. Rule 1 cannot give this. Under rule 2, $a$ must be old because a block contains no ordered triple. The old integer $z$ in the residue modulo $Q$ is therefore $a$.

Now $c=a+2h$ is within the cutoff, so $2q\le 2|h|\le P_r$. The outer endpoint $a+\sigma P_r$ is congruent to $a$ modulo $2q$ because $P_r,q$ are powers of two. It is the farthest representative in $U$. Thus rule 2 favors the child of $a,c$ and puts $c$ before $b$, a contradiction.

## An obstruction shared by both choices

The aligned construction still has infinitely many surviving progressions for **every** assignment. Initialize the bound $M$ to a power of two, which the aligned update preserves. Once $K$ is fixed, $Q=4M$ at every sufficiently large stage. At least $Q-(2M+1)$ residues modulo $Q$ are empty before the block. Take an empty residue other than the last rank. Its cutoff is at least $256M$, so it receives at least five new representatives on this side.

Under rule 1 take $b$ to be the second-nearest representative to the cut and $a$ three places farther out. Under rule 2 take $b$ to be the second-farthest within the cutoff and $a$ three places closer to the cut. In either case $a$ comes before $b$. In the first case the two continuations fall on the opposite side, unused. In the second they lie outside this block's cutoff on the current side. The next block on the side containing the continuations uses the same preference at this node as the current block. Thus $c$ precedes $d$, and the gap magnitude is $3Q$. This shows why the direction theorem does not settle the unrestricted problem.

## Reproduction

Run `node Aligned.js` to check the aligned variant. [Aligned.js](Aligned.js) implements the two rules and the five-term refinement with no external packages. It checks all progressions in the box $[-1024,1024]$ and in a sparse sample at modulus $2^{37}$ under three sign assignments. With all signs negative it finds 7,691 decreasing and zero increasing occurrences among 698,709 sets in the box, and 248 decreasing and zero increasing occurrences among 67,160 sets in the sparse sample. The checker also tests the gap restrictions, localization, and the five-term claim.

The `--one-way` option of [Blocks.py](Blocks.py) uses the original geometric cutoffs for the four-term conclusions alone. [Directed.lean](Directed.lean) checks the direction and five-term arguments conditional on the block and node rules. Its field `lone` records the alignment implication used above when the first value is old and the third is in the current block. The construction of the layout, the cutoff identities, elimination of power-of-two gaps and the quantitative count remain written arguments. [Activation.lean](Activation.lean) separately covers the original rule 1.