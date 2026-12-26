# Obstruction tests for Erdős 552(ii)

This extends the [regular factor construction](../Erdos-552-Positive-Loss.md). The Ramsey question remains open. All bounds here are necessary conditions or equivalent forms of the problem.

## Three-step walks

Take a simple four-cycle-free graph G of degree k−b on k² vertices and a spanning regular subgraph H of degree k−c. Write p=c−b and suppose p<k−c. Denote by T(x) the endpoints, other than x, of the two-step walks in G from x that start with a deleted edge.

**Exact reconstruction.** For every vertex i the score |T(x) ∩ H(i)| is k−c when xi was deleted, and at most p otherwise. Thus H and T together recover G with the original vertex labels. In the first case all of H(i) lies in T(x). In the second, H(i) meets each of the p original neighborhoods used to form T(x) in at most one vertex. See [Net11Decode.lean](lean/Net11Decode.lean).

Write W(x,y) for the number of length-three walks from x to y in H, allowing repeats. Every deleted neighbor y has W(x,y)=0, since a surviving walk would give a four-cycle in G. In particular there are at least p distinct such y other than x.

**Upper bound with no construction hypothesis.** For any simple four-cycle-free H of degree k−c on k² vertices, at most 2c+1 destinations y per x satisfy W(x,y) ≤ t if

$$k>3c^2+4c+(2c+2)t.$$

In fact H(y) contributes at least k−c−t vertices to the defect neighborhood of x. Any two rows H(y) share at most one vertex. Taking 2c+2 rows and subtracting their pairwise overlaps would exceed the defect degree. See [Net11Gap.lean](lean/Net11Gap.lean).

[Net11Ramsey.lean](lean/Net11Ramsey.lean) incorporates both constraints in the restricted Ramsey equivalences. The score gap is required for the same T that satisfies the two intersection bounds. It does not claim every regular graph can be extended.

## Selection lemma

[Select11.lean](lean/Select11.lean) uses conditional expectations with integer weights. With fewer than 2^s tests of size at most k, even q>0 and k≤qr, a single selection meets each designated upper test in fewer than 2r+s items and each designated lower test of size ≥4qs in more than s items. Tests contain no duplicates. This is a tool for preserving paths during degree reduction.

## Replay

From this directory, with the full Lean 4.33.1 toolchain installed, run `sh verify.sh`. It compiles the parent project and the extra modules in a temporary directory, checks both lists of audited declarations and runs `leanchecker --fresh -v Beyond552`. No prebuilt project objects or Mathlib are needed.

