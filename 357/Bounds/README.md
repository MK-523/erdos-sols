# Computer-assisted bounds for problem 357

Write $f(n)$ for the longest valid list and $V(n)$ for the number of valid lists, including the empty one. These calculations give upper bounds. Neither settles the two asymptotic questions in the [parent directory](../).

## Length

The [finite search and pricing argument](scan/Joint.md) gives
$$
 f(n)\le \frac{27067}{57600}n+\sqrt{2n}+28.
$$
Read [FullCross.md](scan/FullCross.md), [Speed.md](scan/Speed.md) and [Review.md](scan/Review.md) for the earlier scans and the transition to the joint test. The three final runs are recorded in [jointA.log](scan/jointA.log), [jointB.log](scan/jointB.log) and [jointC.log](scan/jointC.log).

[Bound.lean](Bound.lean) proves the deduction under the stated hypothesis Joint357.Scan. The combinatorial interpretation and the finite searches are separate written and computational steps. [Axioms.txt](Axioms.txt) extracts the relevant declarations from the prior project replay.

## Counting

The [one-step transition argument](growth/OneStep.md) gives
$$
 \limsup_{n\to\infty}V(n)^{1/n}<1.163863744641.
$$
This uses a written proof and exact arithmetic checks outside Lean. The combined verifier output is in [NewGrowth.log](NewGrowth.log).

The background files give the [covering argument](distribution/old/TwoEndpoints.md), [prefix choices](distribution/Previous.md), [paired intervals](distribution/Growth.md), [matrix estimates](entropy/Growth.md) and [entropy adjustment](entropy/Refund.md). They also discuss older, superseded constants. The certificates here are for the stated bounds and their inputs.

## Reproduction

Run these commands separately from this directory.

```sh
sh lean-replay.sh
sh scan/replay.sh
sh entropy/replay.sh
sh growth/replay.sh
```

The Lean script uses the parent project's pinned toolchain. The other scripts need Python 3, Node.js and a C++17 compiler with signed 128-bit integers. The exhaustive length tests can take substantial time. Keep Python assertions enabled.
