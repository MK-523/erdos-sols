# Erdős problem 475 · Partial results

[Graham's rearrangement conjecture](https://www.erdosproblems.com/475) asks whether every subset of the nonzero residues modulo a prime admits an ordering with distinct nonempty partial sums. The results here leave the conjecture for arbitrary primes unresolved.

The auxiliary integer question asks for an order of distinct nonzero steps in $[-m-s,m]$ of total $s>0$, with **all** partial sums including the initial zero distinct and lying in $[-m,m+s]$. A repeated height is equivalent to a consecutive block of sum zero. [The reduction](Overlap/Reduction.md) shows why an unrestricted integer proof would suffice. Its [finite check](Overlap/lifts.js) separates structural coverage from a direct search for witnesses.

Write $n$ for the size of the input, $H$ for the largest cardinality of a zero-sum subset, and $t$ for the number of distinct nonempty zero-sum subset sizes. The different bounds below are alternatives. None covers all inputs.

## Results on the group question

* [Extending a simple cycle](Overlap/Cycles.md) uses a zero-sum starting set, larger opposite pairs and positive extras. Each extension returns a cycle with lowest positive height one. This yields iterative families for the group and bounded integer problems. [Construction checks](Overlap/Cycles.js) include 17,766 repeat extensions.
* [Codimension](Overlap/GroupRank.md) gives a direct ordering with no proper zero-sum interval if $n-r\ge256\sqrt n$, with $r$ the rank of the zero-set indicators. The note also gives the transfer from Kuang and Wang's stronger asymptotic dimension bound.
* The [direct group argument](SmallMaximum/Group.md) gives distinct partial sums in any abelian group when $n\ge3H$. The decomposition into minimal zero-sum pieces can improve this threshold.
* The [explicit modular argument](Flow/) gives the ordering for a prime modulus $p\ge4.9n$ and $\log n\ge 10^{60}$. The cutoff is very large.

## Bounded integer results

* [Rank condition](Overlap/Rank.md) gives full distinctness if $n\ge13(r+1)+11$ for the rank $r$ of the zero-set indicators over any field. This includes binary rank. The proof has separate, stronger bounds in terms of the two sign counts.
* [Small absolute mass](Overlap/Mass.md) gives full distinctness for $n\ge 204000\cdot 2^{35}k(16k+2)^2$, where $k=\lceil\sum_{x\in U}|x|/m\rceil$. [Reordering short windows](Overlap/MassNear.md) improves the asymptotic sufficient length to $C k^2\log^{19}(k+2)$, allowing arbitrary sign counts and overlaps.
* [Deleting two negatives](Overlap/Arms.md) handles the full nonzero interval $[-m-1,m]$ with $-a,-b$ removed, $a<b$, $a+b=m+2$ and $a\le20$, for all legal $m$. The [uniform recurrence](Overlap/Uniform.md) reduces each larger $a$ to constructing two lists for $2a$ starting values of $m$. The [checker](Overlap/arms.js) verifies the starting paths and the recurrence data.
* [Two positive extras and a large negative](Overlap/Dense.md) solves the total-one family $\{2,m,-(m+1)\}\cup\{\pm x:x\in T\}$ for every $T\subseteq[1,m-1]\setminus\{2\}$ and $m\ge3$. The [checker](Overlap/dense.js) tests every such set through $m=20$.
* [Linked pairs](Overlap/Linked.md) permits overlaps when each minimal zero-sum subset contains two labels with identical incidence across all minimal subsets. [Construction tests](Overlap/check.py) include an example where every selected pair consists of two large negatives.
* [Adding the total](Overlap/Total.md) handles every minimal zero-sum set with an extra positive step $s$ equal to the total, including the cases with large negatives. [JavaScript checks](Overlap/total.js) cover 17,843 instances.
* [Two sparse lists of heights](Overlap/Crossing.md) handles two negative labels meeting every nonempty zero-sum subset, even when both magnitudes are above $m$, if every positive step is at most $m/3$. It gives additional sufficient tests for larger positives.
* [Two distinguished labels](Overlap/Two.md) allows a pair meeting every nonempty zero-sum subset. Two negatives in $[-m,-1]$ always work. For two labels of either sign with magnitudes at most $m$, seven positives and six negatives in the full set suffice.
* [A common label](Overlap/Common.md) handles arbitrary overlaps when one label meets every nonempty zero-sum subset. The main theorem is [verified in Lean](Overlap/Large.lean). The written proof includes an exact criterion for avoiding the final height on a zero-sum-free set.
* [Disjoint minimal zero-sum subsets](SmallMaximum/Disjoint.md) gives full distinctness without any size cutoff. [Lean verifies the full disjoint case](SmallMaximum/Formal/) from the input assumptions. The written argument also covers some overlapping families.
* [Small maximum size](SmallMaximum/Restricted.md) gives full distinctness when $n\ge24H$. No restrictions on the gaps between sizes are needed. [A wider band](SmallMaximum/Slack.md) allows $n\ge3H$ under an additional bound on the magnitudes.
* [Quadratic up to logarithms](Lengths/Polylog.md) gives full distinctness for $n\ge C(t+2)^2\log^{20}(t+2)$ and also applies to arbitrary prescribed lengths. It sharpens the next bound asymptotically.
* [Near-quadratic bound](Lengths/NearQuadratic.md) gives full distinctness when $n\ge(t+2)^2\exp(C\sqrt{\log(t+2)})$ for an absolute constant $C$. It also treats $t$ arbitrary prescribed lengths. The [simpler proof](Lengths/Lengths.md) gives an explicit degree-9 polynomial threshold.
* [One possible size](OneSize/OneLength.md) and [separated sizes](OneSize/SeparatedSizes.md) cover any cardinality if consecutive possible sizes differ by more than the smallest size $g$. Some equality cases also work. [Two disjoint zero sets](OneSize/TwoEnds.md) covers the case of sizes $g,2g$ for $n\ge4g+3$.
* [Changing the endpoint](Overlap/Variable.md) updates a paired path by the absolute difference between its old endpoint and a gap. A second theorem allows mixtures of unequal gaps at every length. The [checker](Overlap/variable.js) covers both constructions.
* [Odd blocks](Overlap/Blocks.md) handles paired magnitudes consisting of a minimum and any arithmetic progression with one extra positive label. It also allows certain unequal gaps, larger initial sets and multiple extras. The [construction tests](Overlap/blocks.js) check 144,352 inputs.
* [Positive extras](PositiveExtras/) covers paired labels with additional positive steps of total above the largest pair. The offset construction gives further families for smaller totals.
* [Two-ended construction](TwoEnds/Long.md) excludes zero-sum intervals of length at least $\lceil(2n+6)/3\rceil$ for $n$ steps. With no consecutive zero-subset sizes the threshold is $\lceil(n+5)/2\rceil$. This proves full distinctness when shorter zero-sum subsets are absent.
* [Merging steps of opposite signs](TwoEnds/Sweep.md) and [a descending zigzag](TwoEnds/Valley.md) give separate sufficient conditions.

## Related rank results

[Hall.md](OneSize/Hall.md) treats forbidden values specified in advance at each proper rank, a separate problem from preventing all collisions. For a budget of $k$ forbidden values per rank it gives the exact universal threshold $n\ge2k$ in prime fields for $1\le k\le9$ and a transfer theorem for larger primes. It credits the known integer criterion.

## Verification

* [Overlap](Overlap/) includes Lean proofs of separated-height avoidance, the [full common-label theorem](Overlap/Large.lean), and the gluing argument for a supplied split with a forced earlier step. Run `./check.sh` there for Lean 4.33.1 and Python checks. The full linked-pair construction is a written proof.
* [Formal](SmallMaximum/Formal/) contains a complete Lean proof for pairwise disjoint minimal zero-sum subsets. Run `./check.sh` there with Lean 4.33.1.
* [PositiveExtras](PositiveExtras/) includes the complete Lean proof of the exterior construction for paired sets.
* [SmallMaximum](SmallMaximum/), [Lengths](Lengths/) and [TwoEnds](TwoEnds/) include selected Lean lemmas, Python implementations or finite tests. Run the check script in each directory with Lean 4.33.1 and Python 3. The direct group calculation also uses Node.js.
* [OneSize](OneSize/) includes exact integer coefficient calculations and bounded path checks. [Flow](Flow/) includes exact numerical checks on the modular inequalities.

The main combinatorial arguments are written proofs. Finite computations test the stated constructions or certify specified finite calculations. These research notes have not undergone external peer review. No priority claim is intended.
