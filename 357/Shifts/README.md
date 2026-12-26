# Fourfold counts at translated differences

[PowerSaving.md](PowerSaving.md) proves that the Fourier prediction for a fourfold count is accurate outside a set of $O(n^{1-\eta})$ shifts for fixed accuracy. The exponent is explicit. [ListShift.lean](ListShift.lean) applies this to consecutive windows of a valid list. The exceptional set necessarily contains zero, the shift required to give a genuine collision.

[Parabola.md](Parabola.md) gives a comparison family with distinct sums and a strictly convex limiting shape. The actual gaps have a reversal, so the example fails a hypothesis of problem 357.

## Verification

Run `sh Shifts/replay.sh` from the parent project. It builds the common prerequisites followed by the 23 modules in this folder. With the pinned Mathlib environment already set up, use `sh Shifts/replay.sh --prebuilt`. [Axioms.txt](Axioms.txt) contains the relevant lines from the earlier Lean replay of the larger project, with unrelated modules omitted.
