# When every nonempty zero-sum subset has the same size

[OneLength.md](OneLength.md) proves the bounded distinctness conclusion under this hypothesis, for any common size and with no cardinality cutoff. [Target.md](Target.md) gives the marked-height theorem used in the proof. For n ≥ 4, an arbitrary forbidden height at each proper rank can be avoided within the band. That statement alone allows repetitions between unknown heights.

Both results are written mathematical proofs. The original conjecture and the unrestricted integer statement remain unresolved here.

## Verification

Run `python3 -B Verify.py` with Python 3.10 or newer, with assertions enabled. The reference output is in [verify.log](verify.log).

* For 1 ≤ m ≤ 4, 1 ≤ s ≤ 3 and 4–6 steps, the checker tests the marked-height theorem for every admissible nonnegative total. It finds a witness, then recursively considers every way to rule it out by assigning a mark at an unused proper rank. Every defeating extension would have to do so. It also verifies the three-label obstruction.
* For 2m + s ≤ 18, the checker enumerates all admissible inputs with exactly one possible nonempty zero-subset size. It independently searches for a bounded simple permutation and verifies its vertices.

The finite searches check the conclusions in these ranges. The arguments for unbounded parameters are in the two notes.
