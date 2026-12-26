# A limitation of the nine-vertex defense on eleven vertices

Alice can win from the **partially played position** below. Bob might avoid this position in the actual game. This example rules out inferring a Bob win in every such position from the two clique bounds on the nine-vertex graph alone.

Take vertices $0,\ldots,8$ and two more vertices $x=9$, $y=10$. Alice has taken $x0$ and Bob has taken $xy$. The 36 edges within the first nine vertices are already split evenly. Among those edges the red ones are

$02$, $23$, $24$, $34$, $15$, $45$, $16$, $26$, $36$, $56$, $17$, $47$, $57$, $08$, $18$, $28$, $48$, $68$.

All other edges among those nine vertices are blue. Neither color has a four-clique there. The 17 unclaimed edges all join $x$ or $y$ to the first nine vertices. Alice moves next and can force a strict win. The generated strategy starts with $y3$.

## Search and check

* [spokes.js](spokes.js) generates 35,750 positions, including 23,660 leaves. Its 84,420 links cover Bob's possible replies. Run `node spokes.js > spokes.txt` in this directory.
* [residual.cpp](residual.cpp) independently solves the remaining game without reading the strategy. Compile with `c++ -O3 -std=c++17 residual.cpp -o residual` and run `./residual 23460268834`. The parameter is the red mask with bit $j(j-1)/2+i$ for edge $ij$ with $i<j$. The output `four 0` means Bob cannot force a four-clique. The stronger `tie 0` means he cannot force even a tie. The cache stores and compares entire positions.

A red four-clique needs a red triangle on the nine-vertex graph with all three corresponding spokes red from either $x$ or $y$. A blue four-clique needs either the analogous blue triangle or a blue edge whose endpoints both have blue spokes from **both** $x$ and $y$. There is no red five-clique because $xy$ is blue and no four vertices in the core form a red clique. Both colors already have triangles. These observations justify the terminal test in the C++ search. The JavaScript search can stop as soon as Alice has a four-clique and every possible blue four-clique contains at least one red edge.

## Lean proof

[Attack.lean](../Erdos778/Attack.lean) proves soundness for strict wins from partially assigned boards. [SpokesNative.lean](../SpokesNative.lean) applies it to the position above. The theorems `core_bound`, `position` and `alice_wins_position` establish the two initial clique bounds, the edge counts and identities, and Alice's strict win with 17 moves left. The specific finite checks use Lean's native evaluator. To replay from the parent directory after building, run

```sh
node K11/spokes.js > K11/spokes.txt
lake env lean -s 65536 -j2 "$PWD/SpokesNative.lean"
```

See also [the paired-spokes obstruction](Pairing.md), which starts with an empty board but constrains Bob's responses.
