# Searching the unbiased game on nine vertices

The exploratory program `scout.cpp` searches for a winning continuation from specified positions. Its return values do not constitute an independently verified strategy certificate.

## Reproduction

Use a C++17 compiler with unsigned 128-bit integer support, such as GCC or Clang. Run these commands from the directory containing the source file.

```sh
c++ -std=c++17 -O3 scout.cpp -o scout
./scout 25000000 2 10 01 23 04 14
./scout 25000000 2 10 01 23 02 12
./scout 25000000 2 10 01 23 24 04
./scout 25000000 2 10 01 23 45 04
```

The arguments specify the node limit, two weights used to order the moves, and an alternating sequence of red and blue edges. Set the optional environment variable `SCOUT_CPU_PCT` to an integer from 1 to 100 to limit the fraction of one CPU core used by the program. A reported value of 1 means Bob, 0 means Alice, and −1 means the limit was reached.

## Opening reduction

By relabeling, Alice begins with 01. Bob chooses 23. Independently swapping the endpoints of each of these two edges and permuting the other five vertices produces four classes of second move for Alice. The search uses a fixed Bob reply for each class.

| Alice's second edge | Class size | Bob's reply | Search result | Recursive calls |
|---|---:|---|---|---:|
| 04 | 10 | 14 | Bob | 2,610,438 |
| 02 | 4 | 12 | Bob | 7,025,171 |
| 24 | 10 | 04 | Bob | 5,911,006 |
| 45 | 10 | 04 | Bob | 5,197,109 |

The four classes cover all 34 legal second moves for Alice. The runs made 20,743,724 recursive calls in total, counting cache hits and discarded choices. These counts refer to four-move starting positions.

## Search reductions

The vertices are numbered 0 through 8. Edge \(i<j\) has bit index \(j(j-1)/2+i\). Each final color has 18 edges, hence a vertex of degree at least four. If a color is triangle-free, the neighbors of that vertex form a clique of size at least four in the opposite color. Consequently replacing both clique numbers by their maximum with three preserves the winner. Neither color can attain a clique on seven vertices.

At each position, the search retains the unclaimed edges needed for each clique still possible in each color. A clique is infeasible if it already contains an opposing edge or if its remaining size exceeds the number of future turns of that color. The first target for a color is the smallest clique that could improve its standing, accounting for Bob winning ties. A free edge outside every live target for both colors cannot affect the outcome. A larger attainable clique containing that edge would also give a target clique containing it. A player can replace picking an irrelevant edge by any relevant edge, exchanging their roles in subsequent play if needed.

For a family of live requirements \(S\), the Erdős–Selfridge potential is \(P=\sum_S2^{-|S|}\). If the defender plays next and \(P<1\), choosing an edge of maximum total incident weight eliminates at least as much weight as the opponent can add on the following turn. The potential remains below one after every opposing move, preventing completion. When the attacker moves next, first allow the largest possible one-move gain. For the four-vertex target the search also discards requirements containing smaller live requirements before trying this test.

The search recognizes a blue attack in one move, or in two moves when two blue requirements of size two share exactly one edge. To certify a sufficient defensive margin afterward, upper-bound the red potential for the next larger clique. If red can play \(s\) times before blue resumes defense, the increase is at most \(2^{s-1}g_1 + 2^{s-2}g_2 + \cdots + g_s\), where the \(g_i\) are the largest distinct-edge incident weights in decreasing order. Each earlier red move can at most double a future edge's incident weight. Blue moves can only reduce these weights. The bound includes a possible red turn after blue completes the attack.

Move ordering is heuristic. At shallow depths the cache relabels vertices by degree and neighborhood statistics. Entries are reused only when both edge masks agree after relabeling. Ties in these statistics may prevent reuse. The program writes progress counters and the final value, without retaining a proof tree.
