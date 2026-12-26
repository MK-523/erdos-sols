# Maker–Breaker four-clique game

On the edges of a complete graph, Alice and Bob claim one unclaimed edge at a time, with Alice moving first. Alice wants all six edges of a four-clique. Bob wants to prevent that for the entire game.

* On **nine vertices**, the certificate below gives Bob a strategy.
* On **ten vertices**, [a direct argument](K10.md) gives Alice a strategy.

Thus ten is the least board order on which Maker can force a four-clique. The blocking strategy restricts to smaller boards by simulating any Bob move outside the smaller board and claiming an extra legal edge instead. If the simulated Bob move is already owned by Bob on the smaller board, again take any available edge. Every real Alice move remains legal in the simulation, and a real red clique would also be a simulated red clique.

## Connection to Erdős problem 778(i)

In the [larger-clique game](https://www.erdosproblems.com/778) on nine vertices, Bob can prevent a strict Alice victory. Play the blocking strategy to give Alice clique number at most three. Bob ends with 18 edges on nine vertices, so some vertex has at least four blue neighbors. If Bob has no triangle, all edges among those neighbors must be red at the end, giving Alice the forbidden four-clique. Bob therefore has a triangle and cannot have the smaller clique number.

On ten vertices, forcing a red four-clique is insufficient to prove a strict victory. A blue four-clique is still possible. The result here does not resolve the general larger-clique question.

## Reproducing the nine-vertex certificate

Run in this directory with a current Node.js installation. No third-party packages are required.

```sh
node generate.js > k9.txt
node verify.js < k9.txt
```

The reference run gives 263,524 rows and 30,055,927 bytes with LF line endings. There are 20,972 internal positions, 242,552 leaves, and 475,328 explicit Alice–Bob transitions. A successful check prints `ACCEPT` and the counts.

## Certificate format

Vertices have labels 0 through 8. An edge with endpoints $i<j$ has index $j(j-1)/2+i$. An edge set is represented by the integer with bits at those indices set.

The file has one position per line, with fields in decimal separated by single spaces. Rows are numbered from zero. Every row represents Alice to move. Each begins with the red mask, the blue mask and the row type. Row zero represents the empty board.

* **Type 0** has a list of pairs of edge indices, possibly empty. All these edges are free and no edge occurs twice. Every four-clique must contain a blue edge or both edges of at least one listed pair.
* **Type 1** has a block of twelve integers for every free edge, in increasing order of the original edge index. Each block gives Alice's edge $x$, the nine images $p(0),\ldots,p(8)$ of a vertex permutation, Bob's edge $y$ in the new labeling, and the index of a later row. For parent masks $A,B$, that child must have masks $p(A\cup\{x\})$ and $p(B)\cup\{y\}$. The edge $y$ must be free after Alice's move and relabeling.

## Why checking the file suffices

At a leaf, Bob answers a move in a listed pair by taking its mate whenever that mate is free. In all other cases he takes any free edge. At the start of every Alice turn each pair is either untouched or already contains a blue edge. Thus no pair can ever be entirely red. This protects every four-clique.

At an internal row every possible Alice move has a legal Bob reply followed by a later row. Relabeling preserves cliques and ownership. Reverse induction from the leaves proves that Bob can keep Alice from claiming a four-clique from the empty board.

The generator uses move ordering, partial symmetry reduction, caching and bounded searches for pairings. The independent checker uses none of these optimizations. It enumerates all 126 four-element vertex sets and validates the supplied replies and pairings directly.
