# Bob wins the clique game on ten vertices

**Result.** In the unbiased game on $K_{10}$ Bob can build a four-clique by his twelfth move and prevent all red five-cliques. Thus he wins under the convention that a tie favors Bob. [Lean proved the game outcome](https://github.com/MK-523/erdos-sols/actions/runs/51902972724). The C++ replay checks the stronger move deadline. Neither proof assumes the result on nine vertices.

Run `sh replay.sh` in this directory. The two programs use C++17 and unsigned 128-bit integers, as supported by GCC and Clang. The script creates a temporary directory, generates one policy at a time and deletes the files on exit. To inspect the raw table for one case, redirect the standard output of `./policy 02` to a file and pass it to `./verify 02` on standard input.

## The four openings

By symmetry Alice can start with 01. Bob replies 23. The remaining edges have four orbits under permutations preserving those two colored edges. Alice's second edge can meet both, just 01, just 23 or neither. Representatives are 02, 04, 24 and 45. The verifier checks a Bob win from each of these four positions.

| Case | Bob turns visited | Reused | One move | Two moves | Explicit replies | Replies completing a four-clique | Defense calls |
|---|---:|---:|---:|---:|---:|---:|---:|
| 45 | 4,456,024 | 1,864,787 | 1,717,038 | 29,330 | 844,869 | 677,378 | 5,249,156 |
| 02 | 4,517,713 | 2,003,219 | 1,614,403 | 22,090 | 878,001 | 708,981 | 6,071,844 |
| 04 | 4,088,193 | 1,752,156 | 1,515,337 | 20,552 | 800,148 | 646,902 | 5,201,507 |
| 24 | 4,766,296 | 2,081,335 | 1,766,944 | 30,255 | 887,762 | 709,191 | 5,748,393 |
| Total | 17,828,226 | 7,701,497 | 6,613,722 | 102,227 | 3,410,780 | 2,742,452 | 22,270,900 |

The first four outcome columns after visits partition those visits. An additional rule for an already completed blue four-clique with potential below one was used zero times. Defense calls count a separate recursive check starting after Bob finishes his clique.

## Strategy and independent verification

[policy.cpp](policy.cpp) looks first for a blue star. It then tries to make a triangle among the leaves while watching for red threats. The search has a depth limit for the blue construction, heuristic move ordering, a finite table and a branching limit. A search failure gives no conclusion.

[verify.cpp](verify.cpp) reads triples of decimal integers giving red edges, blue edges and a suggested reply. Vertices are numbered 0 through 9. Edge $ij$ for $i<j$ has number $j(j-1)/2+i$, and an edge set has a one bit at each of its edge numbers. The verifier constructs all 210 four-sets and 252 five-sets independently.

The verifier uses vertex permutations to give each position a lookup key. Vertices are sorted by their two degrees and the degrees of their colored neighbors, with ties broken by label. The key contains both **full** reordered masks. Equal keys certify isomorphism by composing the two relabelings. Missing an isomorphism only costs time. The checker rejects duplicate keys and uses a row in its original coordinates after verifying that the lookup keys coincide.

At each Bob turn the checker uses one of the bounds below or checks a legal reply. After an ordinary reply it visits every free Alice move. It marks a row as reusable only after all children pass. If Bob has completed a four-clique, the checker switches to defending against five-cliques. All branches strictly decrease the number of free edges. Unused search rows have no role in the proof.

## Why the cutoffs work

For each five-set with no blue edge, let $f$ be its number of free edges and assign it weight $2^{-f}$. All other five-sets have weight zero. Write $P$ for the total weight, $g(e)$ for the sum on targets using a free edge $e$, and $H$ for the maximum of $g$. The verifier works in exact integers scaled by $2^{10}$. A red five-clique contributes one to $P$.

1. **Bob to move with $P<1$.** Bob takes an edge maximizing $g$, removing weight $H$. Alice's next move increases the remaining weight by at most $H$. Repetition prevents any red five-clique. This is the [potential lemma](../Erdos778/Potential.lean).
2. **One move.** If Bob can complete a four-clique now and $P+H<1$, Alice's next move leaves Bob in case 1. A blue move cannot increase any target's weight.
3. **Two moves.** Suppose playing $x$ leaves distinct free edges $y,z$, either of which completes a blue four-clique. Alice can take at most one. Bob completes the clique on his next turn. The first red move increases $P$ by at most $H$, and the second increases it by at most $2H$ because each weight doubles at most once before that move. Thus $P+3H<1$ suffices.
4. **Defense after an explicit completion.** From an Alice turn, try every free $e$. If $P+g(e)<1$, case 1 applies after that move. Otherwise verify a legal blocking response and recurse. The verifier rejects any red five-clique and checks the fully colored case. The blue four-clique persists throughout.

The proof of the outcome uses the verifier together with the cutoffs. It makes no priority claim and does not decide the general problem.

## Lean verification

[Ten.lean](../Erdos778/Ten.lean) proves `Bits.opening_sound`, the soundness of the compact opening-table checker. [Board.lean](../Erdos778/Board.lean) and [Bits.lean](../Erdos778/Bits.lean) relate the edge masks to the original finite board. [FastPerm.lean](../Erdos778/FastPerm.lean) verifies the permutations. [Guard.lean](../Erdos778/Guard.lean) proves the defense after completing a four-clique using the [verified potential and gains](../Erdos778/FastWeights.lean). The [exporter](export.cpp) expands two-move threats into explicit continuations.

[TenNative.lean](../TenNative.lean) proves `Erdos778.not_aliceWinsClique_ten : ¬ AliceWinsClique 10`. [Openings.lean](../Erdos778/Openings.lean) justifies the reductions by symmetry. [ExecAgree.lean](../Erdos778/ExecAgree.lean) proves that the [fast evaluator](../Erdos778/FastExec.lean) computes the same check. Each opening has a separate acceptance proof.

[StrongTen.lean](../Erdos778/StrongTen.lean) retains both score bounds for a single strategy. The [combined run](https://github.com/MK-523/erdos-sols/actions/runs/51910359827) checked `ten_four_both` and `build_four_ten` before applying them in [TenThresholds.lean](../TenThresholds.lean). Run `bash K10/all.sh` from the parent directory to check the whole interval and the threshold for building any four-clique.

| Opening | Table rows | Alice moves checked in rows |
|---|---:|---:|
| [02](../Ten02.lean) | 252,862 | 6,567,666 |
| [04](../Ten04.lean) | 233,213 | 6,039,475 |
| [24](../Ten24.lean) | 267,182 | 6,921,230 |
| [45](../Ten45.lean) | 252,864 | 6,531,174 |
| Total | 1,006,121 | 26,059,545 |

The counts differ from the C++ visit counts because the Lean checker works on exported rows after a Bob reply and checks each free Alice move at each row. Permuted continuations may share rows.

Run `bash K10/native.sh` from the parent directory after [building the Lean library](../README.md#checking-the-lean-code). The script regenerates the four tables, builds Lean's evaluator as a shared library and checks the four proofs in parallel. The [successful run](https://github.com/MK-523/erdos-sols/actions/runs/51902972724) includes the axiom reports. The soundness and reduction lemmas undergo kernel replay. The four table evaluations use `native_decide`, adding trust in Lean's compiler and native execution. The theorem requires no assumption about the accuracy of the C++ generator or exporter.
