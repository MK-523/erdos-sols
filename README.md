# Erdős problems

Proofs and computational work on problems from the [Erdős Problems collection](https://www.erdosproblems.com/).

| Problem | Results | Verification |
| --- | --- | --- |
| [195 · Integer permutations](195/) | [Direction and gap bounds](195/Direction.md) for four-term progressions, plus a [necessary inversion bound](195/Radial.md). The exact unavoidable length remains open. | Written proofs, Lean 4.33.1 lemmas and finite checks |
| [357 · Distinct consecutive sums](357/) | [Computer-assisted bounds](357/Bounds/) and a [packing obstruction](357/Jump.lean). The sublinear bound remains open. | Lean 4.33.1, written proofs and finite computations |
| [475 · Graham's rearrangement conjecture](475/) | Partial results on [bounded integer paths](475/TwoEnds/Long.md) | Written proofs, Lean arithmetic and Python checks |
| [552 · Four-cycles versus stars](552/) | [Five exact values](552/Exact/), [covering criterion](552/Obstruction/Covering.md), [separated families](552/Obstruction/Families.md), [deletion bound](552/Obstruction/Robust.md) and [regular intervals](552/Obstruction/Layers.md). Unbounded savings remain open. | Lean 4.33.1 [structural replay](552/Obstruction/replay.log) and [exact replay](552/Exact/replay.log) |
| [778(i) · Clique game](778/) | Bob wins on [3 through 10 vertices](778/TenThresholds.lean). Exact four-clique thresholds with and without a [specified vertex](778/Rooted/). The general problem remains open here. | [Combined Lean proof](https://github.com/MK-523/erdos-sols/actions/runs/51910359827) with native evaluation and [independent C++ checks](https://github.com/MK-523/erdos-sols/actions/runs/51910359819) |
| [982 · Pinned distances](982/) | Proposed lower bound $\lceil 0.4157n-1/4\rceil$ and sharp special cases. The full question remains open. | Written proofs, exact Python checks and selected Lean results |
| [1082 · Distinct distances](1082/) | Proposed [uniform bound](1082/Uniform320.md) $113n/320$ and [affine estimate](1082/Affine354.md) $D>0.354n-1/3$ for $n\ge4$, with [sharp constants for fixed numbers of radii](1082/AllRadii.md). The general half bound remains open. | Exact BigInt and Python checks, written proofs and selected Lean lemmas |
| [1189 · Irreducible covering sets](1189/) | The sharp limit of $m(k)/k$, a [structural recurrence](1189/Structure/), a [second-order estimate](1189/SecondOrder/) for $\log I(k)$, a [sampling estimate](1189/Relative/), a [grouped sum](1189/Grouped/), and [coefficient](1189/Moments/) and [binary digit-count](1189/Binary/) formulas for $I(k)$ with a relative error bound | Lean 4 and Mathlib |

[Prior work and scope of the claims](1189/SecondOrder/Novelty.md) compares the results with earlier formulas and estimates.

**[1189 manuscript (PDF)](1189/Publication/Irreducible-Covering-Sets.pdf)** · [Editable source and combined Lean replay](1189/Publication/) · [Mathematical review and prior work](1189/Publication/Review.md)

The research draft includes a written height-count theorem for irreducible sets with arbitrary reassignment, both over all sizes and at prescribed interior densities. The combined Lean replay covers the minimum and the fixed-size counting results. The height-count extension is a separate written proof.

Each problem directory contains its own statement, scope and instructions for checking the results. A formal proof verifies a stated theorem. Questions of priority and acceptance by the mathematical community require separate review.
