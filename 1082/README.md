# Erdős 1082 and distinct distances in the plane

[Problem statement](https://www.erdosproblems.com/1082). Let $P$ be a set of $n$ points in the plane with no three on a line. Write $D(P)$ for the number of distinct positive distances. Part (i) asks for $D(P)\ge\lfloor n/2\rfloor$. **This question remains unresolved here.** The stronger pinned question in part (ii) has a known counterexample.

## Proposed results for part (i)

* **[The uniform 0.3503 bound](Uniform3503.md)** and **[the shifted moment](Shifted.md)** give $D(P)>\max(0.3503n,0.35064n-0.32)$ for every $n\ge4$. See [Affine.md](Affine.md) for the extension of the test to all nonnegative distances. [Uniform.md](Uniform.md) records an intermediate result.
* **[More than seven twentieths](SevenTwentieths.md)** gives $D(P)>7n/20$ and $D(P)\ge405n/1157$ for every $n\ge4$. This combines the estimates below, [a matching argument](Radius.md), and a 143-record certificate. [The small cases](Small.md) give a second way to handle orders 20 and 23.
* [An affine bound](Tail.md) gives $D(P)>0.35032n-0.326$ for $n\ge2$. Start here for notation, prior work, the two energy bounds and the certificate method.
* [A finite reduction](Finite.md) gives $D(P)\ge8n/23$ for $n\ge4$, then [a bounded-order argument](Through100.md) gives $D(P)>0.35n$ for $4\le n\le100$.
* [The integral degree refinement](Integer.md) gives $D(P)>0.349n$ for every $n\ge4$.
* [Cuts](Cut.md) and [mixed lengths](CutRobustness.md) give structural restrictions on any least counterexample. [A valuation argument](Ramification.md) proves the half bound for certain coordinate fields. See also the [related pinned question](../982/).
* [Many points on a circle](RichCircle.md), the [inverse argument](Inverse.md) and the [quantitative version](Quantitative.md) address a large concyclic subset. [A regular polygon argument](Regular.md) treats a more structured subset.

## Reproduction and status

These are research notes subject to mathematical review. They build on the work of Yuxuan Zhou, Yi Yu and others cited in the individual files. No priority claim is intended. Exact arithmetic checks certify specific reductions. The geometric arguments, prior theorems and the link from the mathematics to the programs still require review.

Run the following from this folder with Python 3.10 or later, using the standard library and assertions enabled.

```sh
python3 check_tail.py
python3 check_finite.py
python3 check_23.py
python3 check_100.py
python3 check_35.py
python3 check_affine.py
python3 check_3501.py
python3 check_shifted.py
python3 check_3503.py
python3 replay.py
python3 check_coverage.py
python3 check_h8.py
```

[An earlier estimate](Projection.md) has its own checker `check_projection.py`. The separate file [Cut.lean](Cut.lean) checks an arithmetic implication in the cut argument with Lean 4.33.1. [Moment.lean](Moment.lean) checks the integer degree penalty, an abstract shifted-moment lemma and the sign of the cross term on all ordered pairs. The geometric deductions and end-to-end bounds have no Lean formalization here. The second Python program [replay.py](replay.py) uses different subdivisions and polynomial expansion for the first three finite certificates. It shares a heuristic for picking weights.

## Part (ii)

[The eight-point check](check_h8.py) verifies the known obstruction using exact arithmetic in $\mathbb Q(\sqrt3)$. Every pin determines only three positive distances, while the whole set determines four. Hence this example is consistent with the bound in part (i).
