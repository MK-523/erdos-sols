# Erdős problems

Proofs and computational work on problems from the [Erdős Problems collection](https://www.erdosproblems.com/).

| Problem | Results | Verification |
| --- | --- | --- |
| [195 · Integer permutations](195/) | [Direction and gap bounds](195/Direction.md) for four-term progressions, plus a [necessary inversion bound](195/Radial.md). The exact unavoidable length remains open. | Written proofs, Lean 4.33.1 lemmas and finite checks |
| [357 · Distinct consecutive sums](357/) | [Computer-assisted bounds](357/Bounds/) and a [packing obstruction](357/Jump.lean). The sublinear bound remains open. | Lean 4.33.1, written proofs and finite computations |
| [475 · Graham's rearrangement conjecture](475/) | Partial results on [bounded integer paths](475/TwoEnds/Long.md) | Written proofs, Lean arithmetic and Python checks |
| [552 · Four-cycles versus stars](552/) | [Deletion bound](552/Obstruction/Robust.md), [sharp incidence error](552/Obstruction/Sharp.md), [regular intervals](552/Obstruction/Layers.md) and [counting](552/Obstruction/Counting.md). Unbounded savings remain open. | [Lean 4.33.1 replay](552/Obstruction/replay.log) for structural results and intervals. Separate written counting proof. |
| [778(i) · Clique game](778/) | Strategy lemmas for the unbiased game. The general question remains open. | Lean 4 and Mathlib |
| [778(i) · Clique game](778/) | Bob can limit a loss to one and make the opening edge decisive for both colors. The full question remains open. | Lean 4 and Mathlib |
| [982 · Pinned distances](982/) | Proposed uniform lower bound and proofs for several special cases. The full question remains open. | Written arguments and exact Python arithmetic |
| [778(i) · Clique game](778/) | [Bob wins on nine vertices](778/K9/). For all sizes Bob can make any loss reversible by transferring the first edge. The full question is open here. | C++ replay for nine vertices, Lean 4 for general lemmas and cutoffs |
| [1082 · Distinct distances](1082/) | [Proposed lower bound](1082/Diameter.md) of $349n/996$ for $n\ge4$ with no three collinear. The half bound remains open here. | Exact Python certificates, written proofs and selected Lean lemmas |
| [778(i) · Clique game](778/) | Bob wins through nine vertices. For all sizes Bob can make any loss reversible by transferring the first edge. The general case remains open here. | Lean 4 with native evaluation for the finite tables, plus independent C++ replay on nine vertices |
| [778(i) · Clique game](778/) | [Bob wins through ten vertices](778/K10/). For all sizes Bob can make any loss reversible by transferring the first edge. The general case remains open here. | Lean 4 through nine with native evaluation, independent C++ checks for nine and ten |
| [1189 · Irreducible covering sets](1189/) | The sharp limit of $m(k)/k$, a [structural recurrence](1189/Structure/), a [second-order estimate](1189/SecondOrder/) for $\log I(k)$, a [sampling estimate](1189/Relative/), a [grouped sum](1189/Grouped/), and [coefficient](1189/Moments/) and [binary digit-count](1189/Binary/) formulas for $I(k)$ with a relative error bound | Lean 4 and Mathlib |

[Prior work and scope of the claims](1189/SecondOrder/Novelty.md) compares the results with earlier formulas and estimates.

**[1189 manuscript (PDF)](1189/Publication/Irreducible-Covering-Sets.pdf)** · [Editable source and combined Lean replay](1189/Publication/) · [Mathematical review and prior work](1189/Publication/Review.md)

The research draft includes a written height-count theorem for irreducible sets with arbitrary reassignment, both over all sizes and at prescribed interior densities. The combined Lean replay covers the minimum and the fixed-size counting results. The height-count extension is a separate written proof.

Each problem directory contains its own statement, scope and instructions for checking the results. A formal proof verifies a stated theorem. Questions of priority and acceptance by the mathematical community require separate review.
