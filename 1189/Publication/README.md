# Irreducible covering sets with small largest modulus

**AI-assisted research draft · 25 December 2026 · Erdős 1189**

[Read the 26-page paper](Irreducible-Covering-Sets.pdf) · [LaTeX source](Irreducible-Covering-Sets.tex) · [Review and prior work](Review.md) · [Combined Lean entry point](Publication1189.lean)

Let $\alpha=1-\log 2$. Count each set of distinct integers above one once. It must admit a covering of the integers, and every proper subset must fail even when **all residues may change**.

* **Sharp minimum.** For fixed $0<\varepsilon<\alpha/2$ and all sufficiently large integer $x$, every integer size in $[\varepsilon x,(\alpha-\varepsilon)x]$ occurs at height at most $x$. Consequently $m(k)\sim k/\alpha$. [Construction](minimum.tex) · [Lean statement](../Proof/JointComplete.lean)
* **Height cutoff.** For $k/x\to\rho\in(0,\alpha)$ the number $C_x(k)$ of size-$k$ sets with maximum at most $x$ satisfies $\log C_x(k)=(\alpha h(\rho/\alpha)+o(1))x$, with $h$ the binary entropy in nats. Summing over sizes gives $2^{(\alpha+o(1))x}$ sets. This [written extension](height.tex) is outside the Lean proof.
* **Fixed-size count.** The paper gives the [second term of the logarithm](expansion.tex), an [exact recurrence](recurrence.tex) and a [finite relative equivalent](coefficients.tex) for the count itself. The latter has eventual relative error at most $2^{-k}$ and still involves large finite sums. A simple smooth relative equivalent remains open here.

These are claims for review. For the closest precedents and limits on the novelty claim, see [Review.md](Review.md). The manuscript uses the repository byline pending human authorship review. It has not been submitted to a journal.

## What was checked

The [source inventory](inventory.txt) reaches **571 local modules** including the new entry point. The [fresh kernel replay](kernel-replay.txt) completed with exit code 0. It started with an empty checker environment and used compiled dependencies. Local proof sources were checked against the project manifests at [revision 0ca3b6c](https://github.com/MK-523/erdos-sols/tree/0ca3b6c4fff44ab1ff2d67a5ebded947d6cab189/1189). Earlier project directories retain their original reports. Some describe the state before the later combined checks.

The [entry point](lean-output.txt) and [additional reports](audit-output.txt) list 26 declarations. Each reports only `propext`, `Classical.choice` and `Quot.sound`. [Audit.lean](Audit.lean) prints the extra reports over the same import graph. The [separate GitHub Actions run](https://github.com/MK-523/erdos-sols/actions/runs/51884742345) checked a smaller standalone counting project on another branch. The combined replay reported here ran locally.

| In the manuscript | Lean entry points relative to `E1189` |
| --- | --- |
| Minimum interval and limit | `full_interval`, `minimum_asymptotic`, `Catalog.recurrence_limit` |
| Exact minimum, maximum, count | `Results.minimum`, `exact_maximum`, `Results.count`, `Second.catalog_answers` |
| Logarithm and second coefficient | `Results.estimate`, `Second.explicit_error`, `Second.coefficient_limit` |
| Relative equivalent | `Binary.exact_all`, `Binary.relative_error`, `Binary.equivalent` |
| Reciprocal maximum as a real supremum | `Publication.greatest_real`, `Publication.reciprocal_sup` |
| Infinite divisor examples | `Publication.divisor_example`, `Publication.divisor_infinite` |

Section 9 describes differences between the text and the formal proofs. In particular the local Lean theorem for reciprocal mass is exact. Its order-of-growth proof in Section 6 is written separately. Axiom reports do not certify historical novelty or the match to the intended question.

## Reproduction

From a clean checkout, use the pinned Lean 4.33.1 toolchain, `shasum`, `diff` and Python 3.10 or later. Lake needs network access for the dependencies and cache. The build uses the quantitative PNT dependency of [SecondOrder](../SecondOrder/lakefile.toml) for the last two stages. The full process can take considerable time.

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
lake env sh ../Structure/verify.sh
lake env sh ../Binary/verify.sh
cd ../SecondOrder
lake update
lake exe cache get
lake build PrimeNumberTheoremAnd.MediumPNT
lake env sh verify.sh
lake env sh ../Publication/verify.sh
~~~

The last [script](verify.sh) checks manifests, compares the finite checks and both axiom reports, and replays `Publication1189`. Run the fast independent checks from the repository root with

~~~sh
cd 1189/Publication
python3 inventory.py
python3 test_extrema.py
~~~

The [finite search](test_extrema.py) uses the Python standard library and takes no data files as inputs. Its [output](test_extrema.txt) includes witnesses for $5\le k\le16$ and the reassignment example.

To typeset the manuscript independently, copy all `.tex` files into a fresh directory and run `tectonic Irreducible-Covering-Sets.tex` there. The checked-in PDF has its own checksum in [SHA256SUMS](SHA256SUMS). A recompiled PDF may have a different timestamp.
