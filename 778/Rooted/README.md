# A sharp threshold for building a four-clique through a specified vertex

Fix a vertex $y$ **before play begins**. In the unbiased Maker–Breaker game on $K_n$, Maker wants all six edges of some four-clique containing $y$. Breaker wins by preventing this. The smallest board on which Maker wins is

| Maker's turn order | Smallest $n$ |
|---|---:|
| First | 11 |
| Second | 12 |

The [Lean statements](../RootBlockNative.lean) are `rooted_four_first` and `rooted_four_second`. They quantify over all finite board sizes and every choice of $y$. The upper bounds have direct proofs. The lower bounds share one strategy table for eleven vertices. This variant isolates the difficulty with committing to a center in Erdős 778(i). It says nothing about the size of Breaker's largest clique.

If any four-clique is acceptable, the threshold drops to ten for both move orders. This is [the separate unrooted theorem](../TenThresholds.lean), [checked in Lean](https://github.com/MK-523/erdos-sols/actions/runs/51910359827).

## Maker's strategy

Take any free edge through $y$ until the next Maker turn on which there is none. Write $Y$ for Maker's neighbors at $y$ and $t=|Y|$. Maker has taken $t$ edges, all through $y$. Breaker has taken $t$ edges if Maker started, or $t+1$ if Breaker started. Of these, $n-1-t$ are incident to $y$. Consequently the number $m$ of Breaker edges among the vertices in $Y$ satisfies

$$
 m \le 2t-10
$$

in both ranges claimed above. In particular $t\ge5$. At these board sizes there are still unclaimed edges after all the edges at $y$ have been taken.

**Find five vertices with at most one Breaker edge.** Delete any vertex incident with at least two Breaker edges inside the current set. The inequality survives because its left side drops by at least two. At termination the remaining graph of Breaker edges is a matching with isolated vertices allowed. If it has $s$ vertices and $q$ edges, an independent set of size $s-q$ is available. The inequalities $q+10\le2s$ and $2q\le s$ imply $s\ge5$ and $s-q\ge4$. Keep four independent vertices and add any fifth vertex. The fifth can be incident to at most one Breaker edge in the set.

**Force a triangle on the five vertices.** Label three vertices unaffected by the possible missing edge $a,b,c$ and the others $d,e$. Take $ab$. After the reply, take whichever of $ac,bc$ remains free, forming a two-edge path. Breaker must have taken the closing edge by the next Maker turn or Maker completes the triangle. At most one of the first two replies therefore joined the path to $d$ or $e$. Choose one of these two vertices still free to all three path vertices and join it to the middle of the path. Two distinct edges now complete triangles, so one will survive. The triangle together with $y$ gives the required four-clique.

The [game induction](../Erdos778/Rooted.lean), [five-vertex selection](../Erdos778/Five.lean), [triangle strategy](../Erdos778/Triangle.lean) and [combination](../Erdos778/FinishRoot.lean) are proved in Lean independently of the lower-bound search.

## Breaker's strategy

On $K_{11}$ let Breaker start. Remove a potential neighbor of $y$ by taking its edge to $y$. Until only six potential neighbors remain, whenever Maker takes an edge between two of them, remove one of its endpoints if possible. When Maker takes a spoke, remove another available neighbor. If both endpoints of an internal move are already Maker neighbors, remove any available neighbor.

There are two maximal situations after four Breaker moves. Maker either has three spokes, or has two spokes and the edge between their endpoints. All weaker situations that arise are also covered by the generated table. The final game is small enough for a direct search on the edges within the six remaining vertices and their spokes to $y$.

[The generator](generate.js) emits 37,471 positions, 20,952 of them terminal, and 70,700 response links. The [Lean checker](../Erdos778/RootBlock.lean) verifies every link, permutation and terminal blocking condition. A row may specify just a subset of the free board. When Maker plays outside it, simulate any attack inside it. The prescribed response is still free and the required cells of the following row are still available. Induction on the number of real free edges justifies this rule.

The [restriction lemma](../Erdos778/RootedEmbed.lean) transfers the blocking strategy to smaller boards. For the turn change, exclude the non-root endpoint of Breaker's first edge. The remaining ten vertices contain a full board on which Maker is next and Breaker can still block. [ExactRoot.lean](../Erdos778/ExactRoot.lean) assembles both equivalences, with only the Boolean acceptance test as a premise.

## Replay

Run from the parent directory after the library build.

```sh
node Rooted/generate.js > Rooted/block.txt
lake env lean -s 65536 -j2 "$PWD/RootBlockNative.lean"
```

The finite table acceptance uses `native_decide` and therefore trusts Lean's compiler and native evaluation. The general proofs undergo separate kernel replay.
