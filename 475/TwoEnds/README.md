# Additional integer results for Erdős 475

December 25, 2026

The bounded integer question asks for a permutation of distinct nonzero steps in $[-m-s,m]$ with sum $s>0$ whose successive totals, starting at zero, are distinct in $[-m,m+s]$. This archive gives partial results. It contains no unrestricted proof or counterexample.

* Long.md proves that one can exclude every zero-sum interval of length at least $\lceil(2n+6)/3\rceil$ while respecting the bounds, where n is the number of steps. The bound becomes $\lceil(n+5)/2\rceil$ when the sizes of zero-sum subsets are never consecutive. These give full distinctness if shorter zero-sum subsets are absent. Long.py includes the construction, a finite check of the obstruction to sorted interleavings, and examples.
* Sweep.md gives a different construction using matched steps of opposite signs with positive deficits and additional positive steps. Sweep.py checks both numbered conditions and the example requiring two different repairs.
* Valley.md treats a single extra positive step among exact pairs, including several cases of equality. Valley.py checks the explicit orders. The last test uses the accompanying HalfGaps.md, reproduced from the main proof archive.
* GirthBounds.lean checks eight numerical implications used by Long.md. The reasoning by induction, the counts of possible blockers and the other constructions are written arguments. No claim of end-to-end formalization or priority is intended.

Run ./check.sh from the extracted directory with Lean and Python 3 on the path. Alternatively set LEAN to the Lean executable. The reference run used the versions listed in checks.log. Use Python without optimization. SHA256SUMS covers the scripts, notes and exact log.
