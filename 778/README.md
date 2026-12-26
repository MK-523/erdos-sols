# Erdős 778(i) · The unbiased clique game

Alice starts. Players alternately claim one unclaimed edge of the complete graph until none remain. Bob wins ties. [The question](https://www.erdosproblems.com/778) asks whether Bob can win for every $n\ge 3$.

**Partial progress.** The general question remains open here.

## What Bob can guarantee on every board

[The clique theorems](Erdos778/Clique.lean) use the original `AliceWinsClique` definition. `Question` records the open target.

1. **No lead of two.** For every $n$, Alice has no strategy to force a final lead of two or more. The theorem is `no_two_clique_lead`.
2. **Control of possible losses.** Let $e$ be Alice's first edge and let $A,B$ be the subsequent red and blue edges, excluding $e$. By `bob_control`, Bob has a strategy under which any Alice win must satisfy
   $\omega(A)=\omega(B)=s,\qquad \omega(A+e)=\omega(B+e)=s+1,\qquad 2s\le n.$
   In particular, transferring $e$ to Bob reverses the result. The two enlarged maximum cliques intersect exactly in the endpoints of $e$.
3. **Every first reply.** If Alice has a winning opening, then for each possible Bob reply there is a partition satisfying all these conditions with that reply in $B$. See `critical_replies`. This necessary test does not show that a winning strategy exists.

For the second conclusion, on the board without $e$ let $P(A,B)$ mean $\omega(A+e)>\omega(B)$. If Alice cannot force $P$ as second on this board, Bob can prevent it. Otherwise Bob can use the same second-player guarantee and steal the move, forcing $P(B,A)$. In an Alice win both inequalities hold. Adding one edge raises a clique number by at most one, since we can delete one endpoint. The two scores must therefore be equal before adding $e$. See [Dual.lean](Erdos778/Dual.lean) and [Pivot.lean](Erdos778/Pivot.lean).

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

## Nine vertices

[The exploratory search](K9/Scouting.md) returned a Bob win in four opening classes. An [independent C++ checker](K9/) accepted all four, verifying a Bob win on $K_9$ across 69,429,038 visits to Bob turns. The computation is separate from the Lean proofs.

[Ramsey.lean](Erdos778/Ramsey.lean) proves the Ramsey bound needed to treat both clique numbers as at least three for the purpose of comparing scores on nine vertices. [Leaves.lean](Erdos778/Leaves.lean) constructs the target list and proves a criterion for ending a search branch. [Nine.lean](Erdos778/Nine.lean) applies that criterion on nine vertices with the Ramsey premise discharged. These results prove the local rule used by a checker, with the rest of the tree covered by the C++ replay.

## Restricted strategies and potential

[Mirror.lean](Erdos778/Mirror.lean) rules out a family of fixed reflections. Suppose a vertex involution has $m$ transposed pairs and $k<m$ fixed vertices. In the numbering used in the file, Alice first takes the prescribed red member of each two-edge orbit, which forces Bob to take its mate under the reflection rule. She then plays the still-free edge joining vertices $0$ and $m$. The constructed red clique has size $m+1$. The blue graph admits an $m$-coloring even if all remaining edges go to Bob. The static coloring, orbit and size assertions are Lean theorems. The move ordering in this paragraph explains the game consequence.

[Potential.lean](Erdos778/Potential.lean) proves a blocking strategy for a list of targets. Give each still-available target requiring $d$ more cells weight $2^{-d}$. When the total is less than one, the player to move can prevent the opponent from completing any target by always taking a cell of maximum incident weight. The file uses exact natural-number weights scaled by a power of two.

## Written result on pairing strategies

[Pairing.md](Pairing.md) shows that for sufficiently large $n$ a winning Bob strategy must depart from any fixed pairing within $O((\log n)^2)$ replies on some line of play. With a new declared pairing allowed after each departure, the argument gives $\Omega(\log n)$ departures in one play. The blocking lemma is verified in Lean. The remaining combinatorics in this note are a written proof.

[Departures.md](Departures.md) gives a polynomial lower bound by separating the vertices into groups according to when they acquire high blue degree. Its final section applies to any deterministic Bob strategy without asking Bob to declare a pairing. If the strategy wins, there must be one play in which at least $\Omega(n^{1/3})$ rounds change the response it would make to some still-free edge. This is a written result about how replies change, and does not settle which player wins.

[ReplyChanges.md](ReplyChanges.md) strengthens this to $\Omega(n/(\log n)^2)$ rounds on a single play. It counts a round if the response to at least one still-free edge changes, including when its former response was just taken. This bound uses a written potential argument with a defensive move and cleanup move in each cycle.

## Checking the Lean code

Run the following from this directory with Elan installed. The toolchain and Mathlib revision are pinned.

```sh
lake update
lake build
lake env lean Audit.lean
```
