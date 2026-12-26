# Four-term avoidance forces quadratically many ordered triples

The [nonbinary three-block obstruction](ThreeBlocks.md) has a quantitative consequence. Let $n\ge38$, and suppose the three windows
$$A=[0,n-1],\qquad B=[-4n,-1],\qquad C=[n,6n-1]$$
occur in the order $A,B,C$ in an enumeration. Other terms may interleave these windows. Each internal order is arbitrary.

**Theorem.** If the enumeration avoids ordered four-term progressions, then at least $n^2/360$ distinct three-term progressions are ordered, each lying entirely in $B$ or entirely in $C$. We count each set of three values once, whether the order is increasing or decreasing. The result applies also to affine copies of the three windows, including copies with negative scale.

More precisely, for **each** integer $k$ and residue $r$ with
$$\left\lceil\frac n6\right\rceil\le k\le\left\lfloor\frac n5\right\rfloor,\qquad 0\le r<k,$$
there is such a triple in the residue $r\pmod{k}$ with absolute step in
$$\{k,2k,3k,6k,9k\}.$$
For a fixed $k$ the $k$ resulting triples are pairwise disjoint. As $k$ varies their steps come from disjoint sets.

## Proof

Restrict to the subprogression $r+kz$. In the coordinate $z$ the windows $[0,4]$, $[-20,-1]$ and $[6,26]$ lie respectively in $A,B,C$, since

* $0\le r$ and $r+4k<5k\le n$,
* $r-20k\ge-4n$ and $r-k<0$,
* $r+6k\ge n$ and $r+26k<27k<6n$.

The nonbinary obstruction forces an ordered triple of one of the five stated step sizes in the second or third window. Each such triple determines its own index $(k,r)$. Indeed the possible strides $k$ vary by a factor at most $6/5$, while two distinct multipliers in $\{1,2,3,6,9\}$ differ by a factor at least $3/2$. Thus the absolute step determines $k$, and reducing any point modulo $k$ recovers $r$.

Even restricting to $0\le r<\lceil n/6\rceil$ gives an injection from a rectangle of size
$$\left(\left\lfloor\frac n5\right\rfloor-\left\lceil\frac n6\right\rceil+1\right)\left\lceil\frac n6\right\rceil.$$
The first factor is at least $(n-19)/30\ge n/60$ for $n\ge38$. This proves the bound.

These windows are present under the coverage and initial-interval assumptions of [ThreeBlocks.md](ThreeBlocks.md) for $n\ge38$. Thus any successful repair preserving those supports would have to permit a positive proportion of the possible triples in the later windows, at every sufficiently large instance of the obstruction. The existence of such triples alone does not imply a four-term progression.

## Lean verification

[TripleCount.lean](TripleCount.lean) imports the nonbinary obstruction. The theorem `forced` gives a triple for every admissible pair, `recover` proves uniqueness of its index, `many` constructs the injection, and `size` proves the quadratic estimate. From the `195` directory, run the following commands using Lean 4.33.1.

```sh
lean -o ThreeBlocks.olean ThreeBlocks.lean
LEAN_PATH=. lean TripleCount.lean
```
