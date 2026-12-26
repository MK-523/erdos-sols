# The unbiased clique game on nine vertices

Alice takes one uncolored edge, then Bob takes one. Play continues through all 36 edges. Alice wins only if the red clique number is strictly larger.

**Result.** Bob can force at least a tie on $K_9$. This is a computer-assisted proof for one board size. Independent C++ replay accepted all four classes, with the following counts. Visits refer to Bob turns. Completed boards are checked on entry to Alice turns and are counted separately.

| Case | Visits | Distinct replies expanded | Reuses | Potential leaves | Completed boards |
|---|---:|---:|---:|---:|---:|
| 0 | 24,234,468 | 1,386,202 | 808,807 | 22,039,459 | 16 |
| 1 | 9,531,814 | 535,241 | 316,943 | 8,679,630 | 16 |
| 2 | 18,796,606 | 1,056,964 | 737,120 | 17,002,522 | 25 |
| 3 | 16,866,150 | 959,420 | 663,639 | 15,243,091 | 47 |
| Total | 69,429,038 | 3,937,827 | 2,526,509 | 62,964,702 | 104 |

The indices of the cases are explained below. The search and checker are separate implementations. No claim about publication priority is made.

## How to reproduce the calculation

Run `sh replay.sh` from this directory with Clang or GCC supporting C++17 and unsigned 128-bit integers. The script builds two programs in a temporary directory. It generates the policy for one case, verifies it, then reuses the disk space for the next case. The move tables are deterministic and regenerable. Their line order may depend on the C++ standard library.

* [policy.cpp](policy.cpp) searches for Bob replies. If the search exceeds its visit budget, that run proves nothing. None of its heuristic cuts are assumed by the verifier.
* [verify.cpp](verify.cpp) reads the strategy and tries every legal Alice move. It checks Bob's reply, relabelings, completed boards and the potential condition independently. It never relies on the search program's conclusion.
* [Scouting.md](Scouting.md) describes an earlier faster search with additional pruning. The replay does not run or depend on it.

## Opening

Label the vertices 0 through 8. After relabeling, Alice plays 01 and Bob plays 23. Swapping the endpoints of either colored edge and permuting the five unused vertices leaves these four classes of second move.

| Case | Alice | Class size | Bob |
|---|---|---:|---|
| 0 | 02 | 4 | 12 |
| 1 | 04 | 10 | 14 |
| 2 | 24 | 10 | 04 |
| 3 | 45 | 10 | 04 |

The checker tests all $36\cdot34$ opening choices for Alice, including the permutations to these representatives. The case numbers correspond to the four calls in the script.

## What must be checked

On a turn for Alice, check every free edge, or compare actual clique numbers if the board is full. On Bob's turn, first try the sufficient potential condition below. If that fails, relabel the vertices and look up a response. Each key consists of the two entire relabeled masks. The index of edge $ij$ for $i<j$ is $j(j-1)/2+i$. The response must be free. Recurse from that move, and mark a key as proved only after all its children have succeeded. The number of uncolored edges strictly decreases. Reuse is valid because the vertex permutation preserves all legal continuations and both clique numbers.

## Potential condition

Let $k$ be the larger of 3 and the size of Bob's current maximum clique. He can own at most 18 edges and hence $k\le6$. For each $(k+1)$-vertex set containing no blue edge, let $d$ be its number of free edges. If

$$
\sum 2^{-d}<1,
$$

Bob can prevent every red clique larger than $k$. At each turn he chooses a free edge with maximum total weight among surviving targets containing it. His move removes that much weight. Alice's next move can add at most that much, because it doubles the surviving weights on one free edge. A completed red target would have weight one. The checker scales by $2^{21}$ and compares exact integers, since $d\le\binom72=21$.

For $k>3$, Bob already owns a clique of size $k$. For $k=3$, a final red graph with no four-clique forces a blue triangle by $R(3,4)\le9$. On a balanced board this also follows from the average blue degree being four. The neighbors of a blue vertex of degree at least four would form a red four-clique if blue had no triangle.

## Verification boundary

[The Lean leaf theorem](../Erdos778/Nine.lean) proves the potential implication, including the Ramsey step, in the minimax formalization. The move tables and their traversal are checked by a separate C++ program. That distinction matters for the level of trust in the computation. The calculation concerns nine vertices only.
