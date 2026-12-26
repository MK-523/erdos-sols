# Five exact four-cycle versus star Ramsey numbers

Here $R(n)=R(C_4,K_{1,n})$ and $n$ counts leaves. [Five552.lean](lean/Five552.lean) checks the five statements together. The predicate [RamseyEq](lean/Ramsey.lean) means that every red-blue coloring at the stated order contains a red four-cycle or a blue star, and that this fails at every smaller order. The subgraphs need not be induced.

| Leaves | $R(n)$ | Witness vertices | Red edges | Number of vertices by red degree |
|---:|---:|---:|---:|---|
| [83](lean/W83.lean) | 93 | 92 | 414 | 92 of degree 9 |
| [98](lean/W98.lean) | 109 | 108 | 540 | 108 of degree 10 |
| [102](lean/W102.lean) | 113 | 112 | 560 | 112 of degree 10 |
| [582](lean/W582.lean) | 607 | 606 | 7,398 | 354 of degree 24 and 252 of degree 25 |
| [584](lean/W584.lean) | 609 | 608 | 7,446 | 308 of degree 24 and 300 of degree 25 |

## What the certificates check

The witness files supply the adjacency lists and bit masks for the red graph on one fewer vertex. [Fast.lean](lean/Fast.lean) proves that the tests certify a simple undirected graph of the required minimum degree with at most one common neighbor for every pair of distinct vertices. The witness proofs reduce the finite checks in the kernel. No graph search program is trusted.

For 98, 102, 582 and 584, [Upper.lean](lean/Upper.lean) supplies the parity argument. For example, avoiding a blue star on 582 or 584 leaves at order 607 or 609 requires minimum red degree 25. Disjoint second neighborhoods at a vertex $v$ give $24\deg(v)\le N-1<24\cdot26$. Thus every degree is 25, impossible on an odd number of vertices.

For 83 leaves, [Exact83.lean](lean/Exact83.lean) instead rules out a 10-regular four-cycle-free graph on 93 vertices. The 92-vertex witness has degree 9. The argument uses cycles in the graph of pairs without common neighbors, traces modulo 61 and a quotient argument. [Bound83.lean](lean/Bound83.lean) connects this obstruction to the Ramsey equality.

## Prior work

* [Vu's December project](https://github.com/lnv-louis/math/pull/98) already reports 83 and 102. [An earlier study](https://github.com/zach7036/ramsey-c4-stars-102-103) also gives 102. [Doehl's project](https://github.com/JuliBD/erdos-552-rc4-s98) already gives 98 with Lean.
* The two larger witnesses are candidate contributions from **one construction**. The upper bounds were available. In the odd prime-power family $n=q(q-1)-t$ of [Zhang, Chen and Cheng](https://doi.org/10.1016/j.ffa.2016.11.012), the cited even range ends at $2\lceil q/4\rceil=14$ for $q=25$. The values here have $t=18$ and $16$. See also [Boza](https://arxiv.org/abs/2409.12770) and [the comparison in the project notes](../Erdos-552-Positive-Loss.md).
* The numerical statements are separate from priority. A literature search can miss other constructions. No claim of first discovery or first formalization is made.

## Reproduction

Run the following from this directory with the complete Lean 4.33.1 toolchain installed.

```sh
sha256sum -c SHA256SUMS
sh verify.sh
```

On macOS the checksum command is `shasum -a 256 -c SHA256SUMS`. The script uses a clean temporary directory, compiles the 25 modules with warnings treated as errors, audits the five declarations and invokes a fresh kernel replay. The [record](replay.log) ends with `PASS Five552`. The exact and structural projects are independent and have some same-named modules. Run their scripts separately.

For a quick independent check of the five lower bounds run `node check-witnesses.mjs`. It reads just the adjacency lists and marks the unordered pairs around every vertex. A repeated pair would exhibit a four-cycle. This check does not establish the upper bounds.

These finite equalities leave the [unrestricted problem](../Obstruction/Covering.md) open.
