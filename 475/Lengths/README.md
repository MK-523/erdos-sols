# Bounded rearrangements avoiding prescribed interval lengths

[Lengths.md](Lengths.md) gives an explicit degree-9 polynomial threshold for excluding zero-sum intervals at any t chosen lengths. It includes the initial zero and keeps all partial sums in the prescribed band. This gives full distinctness when the t lengths include every possible zero-subset size. The proof uses [Rank.md](Rank.md) for one monotone part of the construction.

[Polylog.md](Polylog.md) improves the asymptotic sufficient size to $O((t+2)^2\log^{20}(t+2))$. It uses a restricted set of orders in the repair step of [Local.md](Local.md), together with the sweep in [NearQuadratic.md](NearQuadratic.md). These are written arguments.

There is no claim that the threshold is sharp. For t = 1 the general bound is 14,507,109,835,375,550,096,478,337. For inputs with just one possible zero-subset size, the separate [one-size argument](../OneSize/) works at every cardinality.

## Replaying the checks

Run `./check.sh` in this directory with Lean 4.33.1 and Python 3.10 or later. Use Python with assertions enabled. Set LEAN to a path if needed.

* [Lengths.lean](Lengths.lean) verifies five arithmetic implications for the counting estimates.
* [Small.py](Small.py) implements the small-step construction and checks 60 generated instances in each orientation. The increasing run uses randomized trials. Its termination with probability one follows from the rank lemma.
* [Audit.py](Audit.py) checks the circle transitions, the four-vertex bound per rank in the examples and the constants. It enumerates reserved orders in small examples, constructs interval tests from vertex pairs, and verifies every order that passes the tests. These examples have far fewer labels than the theorem requires.
* [checks.log](checks.log) contains the recorded replay.

The combinatorial proof is written mathematics. Neither the finite examples nor the Lean arithmetic checks alone prove the theorem.
