# Small maximum size of a zero-sum subset

[Linear.md](Linear.md) proves the bounded integer result when the largest zero-sum subset has at most one two-hundredth of the labels. No restriction on the number or spacing of the possible sizes is needed. The proof partitions a largest zero-sum subset into minimal pieces, then inserts the pieces in separate windows of a bounded path on the remaining labels.

## Checks

Run `./check.sh` with Lean 4.33.1 and Python 3. The LEAN environment variable can specify the Lean executable. Python assertions must be enabled.

* [Linear.lean](Linear.lean) checks the two size inequalities used in localization, the consecutive run lemma on Boolean lists, the numerical capacity bounds, and the geometry of the two-edge trough. [lean.log](lean.log) records the axioms. These lemmas do not formalize the full combinatorial proof.
* [Linear.py](Linear.py) takes a decomposition into minimal zero-sum sets whose union has maximum size. The caller supplies the decomposition. The test generator verifies maximality using residues and exhaustive subset sums on the remaining core, then checks the output permutation, all heights, total and distinctness separately.
* [python.log](python.log) records 166 paths, of which 124 meet the size threshold with equality. Twelve have total one. The tests include both orientations of the single-edge construction and both types of double crossing.
