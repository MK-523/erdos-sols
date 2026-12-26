# Erdős problem 475 · Partial results

[Graham's rearrangement conjecture](https://www.erdosproblems.com/475) asks whether every subset of the nonzero residues modulo a prime admits an ordering with distinct nonempty partial sums. The results here leave the conjecture for arbitrary primes unresolved.

The auxiliary integer question asks for an order of distinct nonzero steps in $[-m-s,m]$ of total $s>0$, with **all** partial sums including the initial zero distinct and lying in $[-m,m+s]$. A repeated height is equivalent to a consecutive block of sum zero.

## Results

* [Direct group argument](SmallMaximum/Group.md) gives distinct partial sums for any abelian group when $n\ge3H$, with a sharper bound for a given decomposition of a largest zero-sum subset of size $H$.
* [Small maximum size](SmallMaximum/) proves full bounded distinctness when the largest zero-sum subset has size $H$ and $n\ge200H$. No spacing restriction is needed.
* [Near-quadratic bound](Lengths/NearQuadratic.md) gives full bounded distinctness for $n\ge (t+2)^2\exp(C\sqrt{\log(t+2)})$ when there are at most $t$ possible zero-subset sizes. The argument also treats $t$ arbitrary prescribed lengths.
* [Two disjoint zero sets](OneSize/TwoEnds.md) covers the case of sizes $g,2g$ for $n\ge4g+3$, and gives further sufficient conditions for two cycles.
* [Separated zero-subset sizes](OneSize/SeparatedSizes.md) gives full distinctness at every cardinality if consecutive sizes differ by more than the shortest. A weak-gap case is also covered. [Hall.md](OneSize/Hall.md) treats prescribed ranks over prime fields separately.
* [Positive extras](PositiveExtras/) proves the paired case with additional positive steps of total above the largest pair in Lean. The offset construction gives further families of smaller totals.
* [An explicit modular range](Flow/) gives the ordering for $p\ge 4.9n$ and $\log n\ge 10^{60}$. This is a written argument with selected numerical checks.
* [Prescribed lengths](Lengths/) excludes zero-sum intervals at any t chosen lengths once the number of steps exceeds an explicit polynomial in t. A smaller bound applies if many steps of the same sign are small.
* [One possible zero-subset size](OneSize/) gives full bounded distinctness in this case for every m and s. The written proof uses avoidance of one prescribed height per rank.
* [Two-ended construction](TwoEnds/Long.md) excludes zero-sum intervals of length at least $\lceil(2n+6)/3\rceil$ for $n$ steps. With no consecutive zero-subset sizes the threshold is $\lceil(n+5)/2\rceil$. This proves full distinctness when shorter zero-sum subsets are absent.
* [Merging steps of opposite signs](TwoEnds/Sweep.md) and [a descending zigzag](TwoEnds/Valley.md) give separate sufficient conditions.

## Verification

[TwoEnds](TwoEnds/) contains the proofs, scripts, checksums and reference log. From that directory run `./check.sh` with Python 3 and Lean 4.33.1. The Lean results there concern arithmetic implications. The combinatorial constructions are written mathematics. Computational examples serve as regression tests. These research notes have not undergone external peer review. No priority claim is intended.
