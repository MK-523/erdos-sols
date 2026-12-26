# Bounded integer paths from disjoint minimal cycles

The main result is `S475.disjoint_minima_solved` in [Disjoint.lean](Disjoint.lean). It formalizes the first theorem of [Disjoint.md](../Disjoint.md) for arbitrary positive integers $m,s$, without a cardinality bound or supplied decomposition.

## Statement and correspondence

* U is a list of distinct nonzero integers of sum $s$, each in $[-m-s,m]$.
* `Pick v U` means that $v$ is a selection without replacement. Appending some remaining labels to $v$ gives a permutation of $U$.
* `Minimal v` means a nonempty zero-sum list with no nonempty proper zero-sum selection. Its definition quantifies over all permutations split into two lists.
* `DisjointMinima U` requires any two such selections from $U$ to be permutations of each other or to have no element in common.
* The output is a permutation with total $s$ whose list of partial sums, including zero, has no duplicates and is contained in $[-m,m+s]$. The use of `scanl` includes both endpoints.

## Proof structure

1. [Band.lean](Band.lean) proves that any legal start and endpoint can be joined in the band using the given steps, without a distinctness requirement.
2. [Balance.lean](Balance.lean) orients a list of two-part pieces so that the two outside sums fall in the required range.
3. [Join.lean](Join.lean) localizes a putative zero interval and proves simplicity and bounds for the joined paths.
4. [Separate.lean](Separate.lean) combines these facts. Its theorem `separator` also permits overlapping minimal cycles when supplied with pieces satisfying the crossing and discrepancy hypotheses.
5. [Cycles.lean](Cycles.lean) derives those hypotheses for a packing that covers all minimal zero-sum selections.
6. [Disjoint.lean](Disjoint.lean) constructs the packing by removing a minimal cycle at a time, selecting a positive member and transferring every other minimal cycle to the remainder.

## Replay

Run `./check.sh` with Lean 4.33.1. Set the LEAN environment variable to use a specific executable. The script compiles the six files into a fresh temporary directory with warnings treated as errors. Only Lean's standard library is needed. The [replay log](check.log) lists the axiom dependencies of the main result as `propext`, `Classical.choice` and `Quot.sound`.

The disjointness hypothesis excludes many inputs, including inputs with minimal zero-sum subsets that share an element. The unconditional integer statement and the full modular question are outside this theorem.
