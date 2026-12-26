# Erdős 195 — controlling the directions and gaps of four-term progressions

**Partial results. The unavoidable length is still either 3 or 4.** This directory concerns one-sided enumerations of all integers. A three-term progression is immediate. If the first two values are $a,b$, then $2b-a$ necessarily occurs later. The unresolved step is to avoid both directions at length four or prove that every enumeration fails.

## Sublinear counts and an attained density-one set

[The counting construction](Thin.md) gives one bijection of **all the integers** with $o(N)$ ordered four-term progressions in $[-N,N]$. It has no ordered five-term progression. For any prescribed function $H$, the same construction guarantees $|h|>H(|a|)+2|a|$ at every occurrence with first term $a$ and step $h$.

Removing the last values of those progressions gives a **single set of symmetric density one** with a four-term-free enumeration. [ThinExample.lean](ThinExample.lean) and [DensityOne.lean](DensityOne.lean) verify the unconditional count and deletion claims. The exceptional set can be infinite, so this does not settle the question on all integers. Density-one avoidance was [previously known](Thin.md#related-work). Here the count includes all occurrences in the full permutation, even when several share an endpoint.

* [The general series criterion](Sublinear.md) gives $o(N/(\log N\log\log N))$ occurrences, among other examples. A matching limitation for this class of blocks is proved there. [ThinCount.lean](ThinCount.lean) proves the construction under an integer divergence hypothesis. [Series.lean](Series.lean) proves the equivalence to unbounded ordinary partial sums for integer budgets. The logarithmic examples and the lower bound are written arguments.
* [The radial construction](Shell.md) proves the step constraint on its own with simpler supports. Its surviving progressions can begin at any fixed integer.
* [The local triple criterion](LocalTriples.md) gives a different threshold at length three.

## Controlling the direction of every occurrence

There is a single enumeration of $\mathbb Z$ with no increasing four-term arithmetic progression and no decreasing five-term arithmetic progression. The remaining decreasing four-term progressions never have a power-of-two gap. The set of their absolute gaps meets **every** interval of length $N$ in $O(N/\log N)$ points. More generally one can prescribe the allowed direction independently at each binary residue class, with the class of a progression determined by its first term modulo the largest power of two dividing the gap.

Read the construction below first, then [the explicit cutoffs and quantitative estimate](Explicit.md) and [the direction theorem](Direction.md). These are written proofs. A block with a new residue class can still give an ordered progression of gap three times the modulus. [The last section of the direction proof](Direction.md#an-obstruction-shared-by-both-choices) exhibits infinitely many such exceptions.

| Question | Result and verification |
| --- | --- |
| Can every occurrence be made to cross zero two terms against two? | Yes, in a different version below. [Refinements](Refinements.md) also protect an arbitrary finite set in all four positions. |
| Would deleting very few values fix that version? | [Disjoint progressions](Packing.md) show why deleting a set of density zero cannot suffice, even on any fixed affine sublattice. |
| Could changing the binary orders alone finish the construction? | [Three consecutive blocks](ThreeBlocks.md) force a surviving progression under the stated coverage assumptions, regardless of how their preferences are chosen. |
| Can one keep the same binary comparison for all unresolved pairs? | [A sharp obstruction](Binary.md) gives an initial interval of at most nine values under the specified rule. [Lean proof](BinaryObstruction.lean). |
| What would any full avoiding enumeration have to do? | [Radial inversions](Radial.md) of factor at least $7/2$ occur about every center at all sufficiently large scales. [Lean proof](RadialSeven.lean) and an independent [certificate checker](CheckRadial.py). |

## What the nonbinary search established

There is an [exact test for interleaving two ray orders](Merge.md). Each progression whose within-ray comparisons already line up forces one comparison across the cut. A pair of conflicting requirements suffices to rule out the merge. Conversely, when the two orders avoid four-term progressions internally and there is no such conflict, the explicit rank formula produces a one-sided bijection. [Merge.lean](Merge.lean) proves that no extra finiteness assumption on the cross comparisons is needed.

For [reflected ray orders](Mirror.md) it suffices to try adjacent reflected pairs. A [kernel-checked certificate and dilation argument](prefix/README.md) force at least $\lfloor n/60000\rfloor$ disjoint inversions across every radial cutoff $n$ in this model. The finite core rules out taking the 69 nearest pairs as the first 69 pairs, even when their order is free.

The [parity obstruction](Split.md) forces an **odd-step** progression in consecutive mixed blocks under the stated coverage assumption. It needs only one parity comparison in each block, with independently chosen preferences and unrestricted orders within both parities. [Quadratic.lean](Quadratic.lean) gives a [quantitative extension](Quadratic.md) to arbitrary interleavings. For every positive $m$, at sufficiently remote cutoffs the total of reversed parity comparisons in both windows and ordered odd-step progressions in the indicated box is at least $m^2$.

[Orbit.lean](Orbit.lean) also verifies that in the sublinear construction every starting value has arbitrarily large surviving steps $u3^j$ for every fixed odd signed $u$. See [what survives](Orbit.md).

The [record obstruction](Record.md) shows why a single common binary order cannot be used to complete every finite prefix. A method requiring only selected prefixes to be safe remains possible. The [reflection theorem](Reflection.md) forces many ordered triples at two prescribed types of centers.

### Nonbinary first blocks and later comparisons

[Three arbitrary finite windows](Windows.md) admit an explicit order avoiding **all** four-term progressions in both directions. The third window puts its far part first. This construction is finite. Extending it to another full negative window forces a decreasing progression if the second window keeps even a single parity split. [Lean proof](Windows.lean).

[Five finite orders](Seeds.md) of sizes 8 through 128 at powers of two eliminate gaps of odd parts one and three for the stated local test. [The gap theorem](GapSpectrum.md) forces each larger odd part in the available range, and [paired starts](GapPairs.lean) give a quadratic lower bound on surviving occurrences. [Triple avoidance in padded windows](Padded.md) suffices in place of binary comparisons.

Even allowing the first block to include **both** signs in arbitrary order with arbitrary holes fails when it contains $[-512,512]$ and the unused parts of the two rays use opposite binary preferences through five times the block radius. [Proof](Mixed.md) and [Lean verification](Mixed.lean).

### Other constructions

* [Comparable magnitudes](BandOrder.md) gives a bijection in which every term of every ordered four-term progression has magnitude between $|h|/13$ and $13|h|$, with a strict upper bound. A variant also eliminates all odd steps, with a weaker lower bound $|h|/445$. [The Lean proofs](BandOrder.lean) include both existence claims and infinitely many surviving examples. The starting point is a [four-interval order](ScaleOrder.md).
* [A bound at each start](Staged.md) gives an order with $|h|<5|a|$ and $O(|a|/\log(2+|a|))$ ordered progressions from each starting integer $a$. This result concerns the number of gaps at a given start, while the direction result concerns their union over all starts.

### Limits of block and residue constructions

| Assumption retained | Consequence under the linked hypotheses |
| --- | --- |
| A fresh first interval and two later windows | [Triple avoidance fails](ThreeBlocks.md) even with completely arbitrary first order. [At least $n^2/360$ triples](TripleCount.md) are necessary in the later windows if no four-term progression occurs. |
| Free middle order | [Three priority comparisons suffice](Middle.md) to force a progression. [One leading residue in each outer window](MiddlePacking.md) gives disjoint witnesses with a bound allowing exceptions. |
| A single ternary split in the middle | [One class first or last](TernarySplit.md) already fails, with unrestricted outer windows. |
| Complete residue priorities in two windows | [Odd divisors are impossible](OddRadix.md). [Both rankings must be opposite binary orders](RadixRigidity.md) even when the modulus is a power of two. |
| Eventual priorities on a single ray | [A binary hierarchy is necessary](OddPriority.md) even if priorities apply only to two narrow bands of pairs. |
| Arbitrary order and holes in the first block | [Opposite binary continuations](FarPairs.md) cannot accommodate an initial interval of 32. |

These restrictions do not cover all permutations. None of the constructions has been shown to eliminate every four-term progression.

## Checking the results

Run the following from this directory using Lean 4.33.1, Python 3.10 or later and Node.js. The script builds the imported Lean modules in a temporary directory, checks the remaining proofs and finite examples, and runs the 25,450-clause reflected-prefix replay. No Mathlib or SAT solver installation is needed.

```sh
sh verify.sh
```

The proof files use Lean and its bundled libraries. [Activation.lean](Activation.lean) verifies localization under the block hypotheses. [Directed.lean](Directed.lean) verifies the direction and five-term deductions under the aligned block hypotheses. The existence of that original infinite construction and its global density estimate are written proofs. The newer [band construction](BandOrder.lean) proves existence from scratch. Each note indicates what was formalized. The executable box checks are finite tests.

## The two-against-two construction

An enumeration is a bijection from the nonnegative integers to the integers. An ordered progression means that the distinct terms
$$a,\quad b=a+h,\quad c=a+2h,\quad d=a+3h$$
occur in this order, with either sign of the integer $h$. Put $R=\{0,1,\ldots\}$ and $L=\{-1,-2,\ldots\}$.

### Theorem

For every integer $K\ge0$ there is one enumeration of all integers with the following simultaneous properties.

1. Every ordered four-term progression has $a,b$ on one side and $c,d$ on the other.
2. Every such progression has $2^K\mid h$.
3. For each fixed $v\ge0$, only finitely many such progressions have $\nu_2(h)=v$.

In particular, if $D$ is the set of positive absolute differences of the ordered four-term progressions, then
$$\lim_{N\to\infty}\sup_{m\in\mathbb Z}\frac{|D\cap[m,m+N)|}{N}=0.$$
Indeed, for each $s$ the set $D$ lies in the multiples of $2^s$ together with a finite set $F_s$. The supremum is bounded by $2^{-s}+(1+|F_s|)/N$. First take $N$ to infinity, then let $s$ grow. Here $s$ is arbitrary after the enumeration has been fixed.

One may simultaneously protect any prescribed finite set of starting and ending values. Choose $2^K$ larger than all their absolute values. In a two-against-two crossing both endpoints have magnitude at least $|h|$.

### Binary comparisons

At depth $v$ a node is a residue class modulo $2^v$. Its two children are its subclasses modulo $2^{v+1}$. A binary order chooses which child comes first at every node. Two distinct integers are compared at their first separating node. On a finite set this is an ordinary recursive sort, since distinct entries eventually separate.

Every progression of step $h\ne0$ alternates between the children of a single node at depth $v=\nu_2(h)$. Consequently a binary order contains no ordered three-term progression. The comparisons of $a,b$ and $c,d$ in the same binary order agree.

### Construction

Use finite blocks $B_1,B_2,\ldots$ on alternating sides, starting on $R$. A block lists only unused values of its side. At the start of a block let $P$ be the set of all previously listed integers on both sides and set
$$M=\max(\{1\}\cup\{|x|:x\in P\}).$$
The block must include every unused value of its side of absolute value at most $5M$. It can include additional values. In particular $M$ grows without bound and all integers are eventually reached.

Each node eventually receives two permanent child preferences, one for each side, opposite to each other. At depths below $K$ give all nodes these preferences at the outset, arbitrarily subject to opposition. At the start of each block call a node **active** if its depth is below $K$ or it contains at least two elements of $P$. The active nodes form a finite tree closed under taking ancestors. Activity persists.

The following rules specify the current block's binary sort and how its finite support is enlarged.

* At an active node, use its permanent preference for the current side. First construct the contents of the second child recursively, including its targets. Let $H$ be the greatest magnitude included there in this block, or zero if none. Add to the first child's targets every unused integer in it on the current side of magnitude at most $2H+M$. Construct that child recursively. Output the first child before the second.
* At an inactive node, take just the assigned targets. Sort them by a binary order on that whole subtree. At each node in it containing a single old integer, put the child of that integer first. Other choices are arbitrary. No extra targets are added there.
* After the block, at each newly active node set the permanent preference for the side just listed to the **reverse** of the comparison just used there. Give the other side the opposite preference. Previously assigned preferences never change.

All newly active nodes have had a comparison specified, even if just one child contained new entries. Since the active tree at the start is finite and each target enlargement is finite, this constructs a finite block. In the absence of active nodes the root simply uses the inactive rule.

### Proof

Suppose an ordered progression occurs. Let $i$ be the block of $b$, and let $U$ be the separating node at depth $\nu_2(h)$. As $a,b$ have been seen by the end of $B_i$, $U$ is active from the next block onwards. In any later block on a given side, all entries in $U$ are ordered across its children by the permanent preference of that side.

**First suppose that $b,c,d$ are on the same side.** If $U$ was active at the start of $B_i$ and $b$ is in its second child, then $c$ is in its first. We have $|c|\le 2|b|+M$ if $a$ is old. If $a$ is in $B_i$, all three of $a,b,c$ are on the same side, so $|c|\le 2|b|$. Thus $c$ must already be old or appear before $b$ in $B_i$, a contradiction.

If $U$ was active and $b$ is in its first child, $a$ must be old. If $c$ is in $B_i$, it is in the second child and $|d|\le2|c|$ since $b,c,d$ are on the same side. The enlargement puts $d$ before $c$ unless it was already old. If $c$ is later, then $c,d$ must both be in the next block on this side, since $|c|,|d|\le5\max(|a|,|b|)$. Its permanent comparison puts $d$ before $c$.

If $U$ was inactive, the child of $a$ comes first in the current block, either because $a$ is old or because $a,b$ occur in this order in the block. Thus $c$ cannot be in $B_i$ after $b$. Once again $c,d$ must be in the next block on this side. The new permanent preference is reversed, putting $d$ before $c$.

**Next suppose that $a,b,c$ are on one side and $d$ is on the other.** The magnitudes decrease through $a,b,c$, and $|d|\le 2|a|$. If $b$ is later than the block of $a$, the intervening opposite block has already covered $d$. If $a,b$ share a block, $c$ cannot be there by three-term avoidance. The next opposite block covers $d$ before $c$. Both cases contradict the order.

**Only the two-against-two crossing remains.** Here $|h|\le |a|$ and $|c|,|d|\le 3|a|$. If $b$ were in a later block than $a$, both $c,d$ would have been covered by the intervening opposite block. Thus $a,b$ are together in $B_i$, and $c,d$ together in $B_{i+1}$. If $U$ was active at the start of $B_i$, the two opposite permanent preferences rule this out. So $U$ was inactive and became active just after $B_i$. This proves $\nu_2(h)\ge K$ and confines all exceptions at $U$ to one specific pair of finite blocks. There are only $2^v$ nodes at each depth $v$, proving finiteness. $\square$

## Scope and background

The remaining issue is the first block in which a previously inactive node contains two listed entries. The proof gives no uniform finite bound over all depths. Taking $K$ to infinity changes the enumeration and need not preserve finite positions for any fixed integer.

The problem statement is [Erdős 195](https://www.erdosproblems.com/195). For the one-sided enumeration convention see [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean). The argument adapts the binary order and recursive extension idea in [B. S. Ho, a four-term-free permutation of the positive integers](https://arxiv.org/abs/2609.12780). Related work includes [S. Adenwalla](https://arxiv.org/abs/2211.04451) on five-term avoidance on the integers and restricted differences on the positive integers, and [W. Thompson](https://arxiv.org/abs/2609.13350) on finitely many starts. No priority claim is made.

[SignSplit.lean](SignSplit.lean) proves a separate sufficient condition for avoiding odd steps using a sign-dependent parity choice. Run it with Lean 4.33.1 using `lean SignSplit.lean`. It uses only Std.
