# Erdős 778(i) · The unbiased clique game

Alice starts. Players alternately claim one unclaimed edge of the complete graph until none remain. Bob wins ties. [The question](https://www.erdosproblems.com/778) asks whether Bob can win for every $n\ge 3$.

**Partial progress.** Bob wins for $3\le n\le10$. [Lean checked the full interval](https://github.com/MK-523/erdos-sols/actions/runs/51910359827) as `Erdos778.three_through_ten` in [TenThresholds.lean](TenThresholds.lean). The unrestricted game on eleven vertices and the general question remain open here.

## What it takes to force a four-clique

When only the builder's score matters, the sharp thresholds are

| Four-clique requirement | Builder plays first | Builder plays second |
|---|---:|---:|
| Any four vertices | 10 | 10 |
| [Through a vertex specified in advance](Rooted/) | 11 | 12 |

The first row follows from two second-player strategies. On nine vertices the second player can block all four-cliques, and on ten the second player can build one. Strategy stealing and board restriction settle both move orders at all sizes. See [FourThreshold.lean](Erdos778/FourThreshold.lean) and `Erdos778.unrooted_four` in the combined run. The game in 778(i) also requires a comparison of the two final scores.

## Ten vertices

[The ten-vertex strategy](K10/) ensures a blue four-clique by Bob's twelfth move and no red five-clique. An independent C++ verifier accepted all four opening classes across 17,828,226 visits. [Lean verified all four tables and the combined theorem](https://github.com/MK-523/erdos-sols/actions/runs/51902972724). The conclusion of [TenNative.lean](TenNative.lean) is `¬ AliceWinsClique 10`. The tighter move deadline is from the independent C++ check. The table computations use `native_decide` and trust Lean’s compiler.

## Results through nine vertices

[Lean checked the nine-vertex theorem](https://github.com/MK-523/erdos-sols/actions/runs/51899107229) using [NineNative.lean](NineNative.lean). Bob can keep Alice from taking any four-clique. If he had no triangle on the final board, all edges among four of his neighbors at a vertex of blue degree at least four would be red. Such a vertex exists because Bob takes 18 edges. Thus Alice scores at most three and Bob at least three. See [the blocking strategy and its generator](Weak/).

* [Replay.lean](Erdos778/Replay.lean) proves why accepting a table implies a Bob win. It checks all legal Alice moves, every relabeling, the legality of Bob's response and the resulting position. At leaves, every red target is blocked by a blue edge or by two free edges Bob can pair. The strategy graph is well founded because each round consumes two edges.
* The nine-vertex table contains 263,524 positions and 475,328 transitions. The JavaScript verifier checks it independently. A [separate C++ strategy and checker](K9/) cover all four opening classes in 69,429,038 visits.
* [SmallNative.lean](SmallNative.lean) uses [six smaller strategies](Small/) to verify the cases through eight. Each leaf supplies a blue clique and blocks red cliques one larger. These board sizes were settled in [Cambie and Provoost, Proposition 9](https://arxiv.org/abs/2505.03497).
* The soundness theorem and the general game lemmas use only Lean's standard axioms and undergo kernel replay. The specific finite tables use `native_decide`, so those results additionally trust Lean's compiler and native evaluation. The search programs themselves need no correctness assumptions.

[Ramsey.lean](Erdos778/Ramsey.lean), [Leaves.lean](Erdos778/Leaves.lean), [Nine.lean](Erdos778/Nine.lean) and [Pairs.lean](Erdos778/Pairs.lean) contain the blocking lemmas. On ten vertices [Alice can force a four-clique](Weak/K10.md), so the blocking strategy alone stops working.

## What Bob can guarantee on every board

[The clique theorems](Erdos778/Clique.lean) use the original `AliceWinsClique` definition. `Question` records the open target.

1. **No lead of two.** For every $n$, Alice has no strategy to force a final lead of two or more. The theorem is `no_two_clique_lead`.
2. **Control of possible losses.** Let $e$ be Alice's first edge and let $A,B$ be the subsequent red and blue edges, excluding $e$. By `bob_control`, Bob has a strategy under which any Alice win must satisfy
   $\omega(A)=\omega(B)=s,\qquad \omega(A+e)=\omega(B+e)=s+1,\qquad 2s\le n.$
   In particular, transferring $e$ to Bob reverses the result. The two enlarged maximum cliques intersect exactly in the endpoints of $e$.
3. **Every first reply.** If Alice has a winning opening, then for each possible Bob reply there is a partition satisfying all these conditions with that reply in $B$. See `critical_replies`. This necessary test does not show that a winning strategy exists.

For the second conclusion, on the board without $e$ let $P(A,B)$ mean $\omega(A+e)>\omega(B)$. If Alice cannot force $P$ as second on this board, Bob can prevent it. Otherwise Bob can use the same second-player guarantee and steal the move, forcing $P(B,A)$. In an Alice win both inequalities hold. Adding one edge raises a clique number by at most one, since we can delete one endpoint. The two scores must therefore be equal before adding $e$. See [Dual.lean](Erdos778/Dual.lean) and [Pivot.lean](Erdos778/Pivot.lean).

## What an Alice win would imply on other boards

Suppose Alice wins on $K_n$. Delete any nonempty subset $D$ of a star. On the remaining board, the second player can force a tie or better. In case of a tie, adding $D$ to the second player's graph raises its clique number by one. This is [`star_second`](Erdos778/Star.lean).

The reason is that any edge of $D$ can serve as Alice's winning opening, by permutation symmetry. The reserve lemma then allows the other edges of $D$ to be granted in advance without losing the second-player guarantee. Deleting the center from a clique removes every possible benefit of the extra edges and costs at most one vertex.

There is also a simultaneous necessary condition. Choose any surviving edge $f$ as the first move. [`star_replies`](Erdos778/Star.lean) gives a partition with the correct alternating move counts, with $f$ on the first player's side and equal final scores. Adding $D$ to **either** side separately must raise that side's score by one. This is an existence statement about a partition. It does not say every play ends with that property.

## What happens two vertices below a possible Alice win

[Jump.lean](Erdos778/Jump.lean) formalizes the distance-two restriction in [Malekshahian and Spiro, Proposition 6](https://arxiv.org/abs/2410.18304). If Alice can force a win on $K_n$, Bob can prevent her winning on $K_{n+2}$.

The proof gives more information in the reverse direction. Suppose Alice wins on $n+2$ vertices, with $n\ge 1$. Then on $n$ vertices the second player can force a strict win or a tie with a special property. There must exist a two-coloring of the vertices making some maximum clique of the second player monochromatic but no maximum clique of the first player monochromatic. The theorem is `Jump.shadow_second`. For every prescribed first edge, `Jump.simultaneous` gives an equal-score partition with **two** vertex colorings, distinguishing the two players' maximum cliques in opposite directions.

## Eleven vertices

* [Three smaller games](K11/Factor.md) give Bob a four-clique and prevent red five-cliques from a position with seven blue spokes, a red four-clique and 40 edges free. [Lean checked](https://github.com/MK-523/erdos-sols/actions/runs/51912070055) the combination rule and all three strategies.
* [SpokesNative.lean](SpokesNative.lean) proves a strict Alice win from [one partially assigned position](K11/), with 17 edges still free. [The Lean replay](https://github.com/MK-523/erdos-sols/actions/runs/51906303779) checks 35,750 rows by native evaluation. The statement starts with 19 edges of each color.
* [A broader pairing obstruction](K11/Pairing.md) shows that Alice beats the standard rule of starting on the nine-vertex core, replying within the core, and pairing the two incident edges at each core vertex. [Lean checked](https://github.com/MK-523/erdos-sols/actions/runs/51908288536) `Erdos778.defeats_pairs` for all choices of core replies under those rules. The result leaves unrestricted replies open.

## A four-clique through a specified vertex

If one vertex is specified before play and the only goal is to build a four-clique through it, the sharp thresholds are **eleven vertices when starting and twelve when moving second**. See [the strategies and proofs](Rooted/) and [the successful Lean check](https://github.com/MK-523/erdos-sols/actions/runs/51909999569) of both equivalences in [RootBlockNative.lean](RootBlockNative.lean). In particular, a second player who wants to force a four-clique on eleven vertices needs flexibility in which vertices to use.

## A common winning move

[Collision.lean](Erdos778/Collision.lean) proves a second necessary condition for an Alice win. At a given position, ask separately whether each color could force a **strict** win if given the next turn. When each has a winning move and those moves differ, play both. Each side sees the other move as a reply to its own, so the property persists. The Lean theorem `Collision.necessary` shows that some balanced position reachable by these rounds must have exactly one winning move for each player, the same edge for both.

[An explicit position on fourteen vertices](K14Obstruction.md) exhibits this phenomenon even under an involution exchanging colors. Its 2,048 completions are checked by a [standalone JavaScript program](check-k14-obstruction.js). The example starts with assigned edges. It does not establish reachability by such a history from the empty board.

## Connection to the original game

[Bridge.lean](Erdos778/Bridge.lean) includes the board and minimax definitions from [Formal Conjectures, problem 778](https://github.com/google-deepmind/formal-conjectures/blob/ba098c2f3af17e98e35a4a5f0ed8f207ef4be685/FormalConjectures/ErdosProblems/778.lean), under the [Apache 2.0 license](LICENSE-FormalConjectures). The theorem `firstWins_iff` converts the one-edge game from any position with exact remaining fuel. Its corollary `unbiased_iff` covers the initial position for any payoff. The translation uses that a legal nonempty move with bias one is a singleton.

## Strategy lemmas

[Game.lean](Erdos778/Game.lean) treats finite alternating games whose winning condition improves when a player obtains more cells or the opponent obtains fewer.

* `reserve` shows that a player with a second-player guarantee may take any one cell in advance and retain the guarantee as second player on the remaining board. If the original strategy asks for the reserved cell, play a spare one and apply the same argument recursively.
* `steal` deduces the corresponding first-player guarantee.
* `meet` plays two compatible strategies against each other to obtain an actual partition satisfying both terminal guarantees and the correct move counts.

[Test.lean](Erdos778/Test.lean) proves two consequences.

* `reply_test` is a necessary condition for a successful opening. After **any** chosen first reply there must be a partition with that reply on the responder's side, the correct move counts and the original second-player guarantee holding in both orientations of the partition.
* `no_margin_two` rules out a forced lead of at least two whenever each player scores by the same increasing integer function and one cell can raise the score by at most one. Give a copy of the opening cell to each side in the two guarantees. At the resulting partition each side would have to outscore the other even before adding the copy.

## Restricted strategies and potential

[Mirror.lean](Erdos778/Mirror.lean) rules out a family of fixed reflections. Suppose a vertex involution has $m$ transposed pairs and $k<m$ fixed vertices. In the numbering used in the file, Alice first takes the prescribed red member of each two-edge orbit, which forces Bob to take its mate under the reflection rule. She then plays the still-free edge joining vertices $0$ and $m$. The constructed red clique has size $m+1$. The blue graph admits an $m$-coloring even if all remaining edges go to Bob. The static coloring, orbit and size assertions are Lean theorems. The move ordering in this paragraph explains the game consequence.

[Potential.lean](Erdos778/Potential.lean) proves a blocking strategy for a list of targets. Give each still-available target requiring $d$ more cells weight $2^{-d}$. When the total is less than one, the player to move can prevent the opponent from completing any target by always taking a cell of maximum incident weight. The file uses exact natural-number weights scaled by a power of two.

## Written results on pairing strategies

[Linear.md](Linear.md) gives the strongest bound in these notes. If a deterministic Bob strategy wins, there is a play in which $\Omega(n)$ rounds change the planned response to at least one still-free move. This is a written asymptotic argument with a small absolute constant. The following earlier proofs illustrate the successive improvements.

[Pairing.md](Pairing.md) shows that for sufficiently large $n$ a winning Bob strategy must depart from any fixed pairing within $O((\log n)^2)$ replies on some line of play. With a new declared pairing allowed after each departure, the argument gives $\Omega(\log n)$ departures in one play. The blocking lemma is verified in Lean. The remaining combinatorics in this note are a written proof.

[Departures.md](Departures.md) gives a polynomial lower bound by separating the vertices into groups according to when they acquire high blue degree. Its final section applies to any deterministic Bob strategy without asking Bob to declare a pairing. If the strategy wins, there must be one play in which at least $\Omega(n^{1/3})$ rounds change the response it would make to some still-free edge. This is a written result about how replies change, and does not settle which player wins.

[ReplyChanges.md](ReplyChanges.md) strengthens this to $\Omega(n/(\log n)^2)$ rounds on a single play. It counts a round if the response to at least one still-free edge changes, including when its former response was just taken. This bound uses a written potential argument with a defensive move and cleanup move in each cycle.

## Checking the Lean code

Run the following from this directory with Elan installed. The toolchain and Mathlib revision are pinned.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Data.Finset.Card Mathlib.Data.Finset.SDiff
lake build
lake env lean Audit.lean
lake env leanchecker -v Erdos778
bash K10/all.sh
node Weak/verify.js < Weak/k9.txt
(cd K9 && sh replay.sh)
sh K10/replay.sh
node Rooted/generate.js > Rooted/block.txt
lake env lean -s 65536 -j2 "$PWD/RootBlockNative.lean"
node K11/factor.js
lake env lean -s 65536 -j2 "$PWD/LocalNative.lean"
node K11/spokes.js > K11/spokes.txt
lake env lean -s 65536 -j2 "$PWD/SpokesNative.lean"
```

Node.js and a C++17 compiler are needed for the generated certificates and the separate C++ replay. [The main workflow](../.github/workflows/check-778.yml) runs the checks through the C++ replay on Ubuntu. [A separate workflow](../.github/workflows/lean-k10.yml) runs the ten-vertex Lean verification and combines all eight board sizes.
