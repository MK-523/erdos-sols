# The smaller clique games

Run `node generate.js n` with an integer from 3 through 8. The output is a strategy table for [SmallNative.lean](../SmallNative.lean). See [the project instructions](../) for verification.

| Vertices | Rows | Pairing leaves |
|---:|---:|---:|
| 3 | 2 | 1 |
| 4 | 2 | 1 |
| 5 | 23 | 15 |
| 6 | 154 | 124 |
| 7 | 207 | 180 |
| 8 | 12,860 | 10,417 |

The format follows the [nine-vertex certificate](../Weak/), with two changes. The permutation block has one entry per vertex. A leaf starts with the decimal vertex mask of a blue clique. The pairs must block every red clique one larger than that blue witness.
