# Erdős 1189 · Structural minimum and counts

For a fixed size $k$, let $I(k)$ count irreducible sets of distinct moduli and let $m(k)$ be the smallest attainable largest modulus. Irreducibility allows all residues to be reassigned when testing a proper subset. [Structure.md](Structure.md) gives the definitions, recurrence, estimates and proof outline.

## Results

- [Results.lean](Results.lean) proves an exact recurrence for $m(k)$ for every $k\ge5$, nonexistence for $k<5$, and an exact sum for $I(k)$. The recurrence groups sets by their least common multiple and removes one prime digit at a time. [ShapeFurther.md](ShapeFurther.md) explains the elimination step and [HyperLimit.md](HyperLimit.md) explains the period sum.
- For $k\ge10$, the prime-power sum $A(k)$ from [the numerical approximation](Structure.md#2-a-numerical-approximation-to-the-logarithm) satisfies

$$
 A(k)-28k\log k\le\log I(k)\le A(k)+25k(\log k)^2.
$$

- [Structure1189.lean](Structure1189.lean) proves that a directly generated sum $G(k)$ satisfies $0\le I(k)-G(k)\le 2^{-k}I(k)$ for all sufficiently large $k$. The bound on the number of input lists concerns the outer sum. Individual antichain computations can still be expensive.

[Counting.md](Counting.md) is a separate mathematical draft. The [second-order proof](../SecondOrder/) formalizes its equation (2) via a discrete argument. The additional error estimates in equations (1) and (10) remain written claims. The recurrence and relative equivalent still involve finite combinatorial sums. The work is AI-assisted and makes no claim of priority or independent peer review.

## Verification status

All 461 base modules and 44 supplement modules compiled from source with Lean 4.33.1. A [fresh kernel replay](kernel-replay.txt) of `Structure1189` and its complete import closure returned exit status 0. The 1,001 axiom reports from this build listed only `propext`, `Classical.choice` and `Quot.sound`.

The supplement's entry point was renamed from `EndToEnd` to `Structure1189` because [the base](../Proof/EndToEnd.lean) already contains an `EndToEnd` module. The checked file has the same source bytes as the original supplement entry point. The new name lets both modules appear in one dependency graph.

## Reproduce

Run these commands from the repository root with Lean's version manager and `shasum` installed. The two scripts check the base and supplement in order. The supplement script checks both source manifests, compiles all 44 modules and runs `leanchecker --fresh -v Structure1189`.

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
lake env sh ../Structure/verify.sh
~~~

## Computational checks

These programs are independent of the formal proofs. From this directory, run `python3 sample.py 8` with Python 3.10 or later to enumerate the small cases. The program checks the following values.

| $k$ | $I(k)$ | $m(k)$ | Greatest attainable maximum |
|---|---|---|---|
| 5 | 1 | 12 | 12 |
| 6 | 4 | 24 | 24 |
| 7 | 15 | 36 | 48 |
| 8 | 65 | 36 | 96 |

Run `node bounds.js` for numerical bounds up to $k=10^{12}$. It uses integer intervals for logarithms and stops if a comparison is ambiguous or the sieve is too short. Each row gives $k$, lower and upper bounds on $A(k)$, lower and upper bounds on $\log I(k)$, lower and upper bounds on the decimal digit count of $I(k)$, the number of items before the final segment, and that segment's prime and copy index. See [Scale.lean](Scale.lean) for the inequalities before the constants are rounded.
