# Erdős 1189 · Second-order asymptotic for the logarithm of the count

Let $I(k)$ count irreducible sets of $k$ distinct moduli greater than one. A set admits a covering choice of residues over all integers. No proper subset admits any covering choice, even with fresh residues. Each set contributes once.

Put $g_j=\log(1+1/(j+1))$ for $j\ge 0$, and define

$$
\tau=\sum_{j\ge0}g_j^2,\qquad \beta=\sum_{j\ge0}g_j^2\log g_j,\qquad v=\log k.
$$

For the natural logarithm of the count, the estimate is

$$
\log I(k)=\frac{4\sqrt\tau}{3}\frac{k\sqrt k}{\sqrt v}
\left(1+\frac{-\tfrac12\log v+\tfrac12\log\tau+\tfrac{11}{6}-\beta/\tau}{v}
+O\left(\frac{(\log v)^2}{v^2}\right)\right).
$$

The error is relative to the leading term for $\log I(k)$. Exponentiating this approximation would leave a large multiplicative uncertainty in $I(k)$. The [sparse sum](../Structure/Structure.md) is a separate result for the count itself.

## The statements

[SecondOrder1189.lean](SecondOrder1189.lean) contains the entry points.

| Declaration in E1189.Second | What it proves |
|---|---|
| `explicit_error` | A constant bounds the absolute error by the displayed remainder for every sufficiently large integer $k$. |
| `coefficient_limit` | After dividing by the leading term, subtracting one, multiplying by $v$ and adding $(\log v)/2$, the limit is $(\log\tau)/2+11/6-\beta/\tau$. |
| `count_result` | Both series converge, $\tau>0$, and the estimate applies to the cardinality of the family defined using integer covers. |
| `catalog_answers` | The leading asymptotic and the two exact extrema in the formulation checked in [Catalog1189.lean](Catalog1189.lean). |

The [source comparison](Novelty.md) distinguishes prior results, including the finer written estimate relative to the area by Rusakiewicz Serna. The [scope audit](ScopeAudit.md) examines the quantifiers in the minimum theorem. This work is AI-assisted.

## How the proof obtains the correction

1. [SecondCount.lean](SecondCount.lean) uses the signed counting bounds from the structural supplement. They imply an absolute error at most $28k(\log k)^2$ between $\log I(k)$ and the sum over $1\le r\le k$ of the fractional optimum at budget $r$. This is small enough for the stated expansion.
2. [PrimePNT.lean](PrimePNT.lean) uses the quantitative [MediumPNT theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/3853b4ba456ebf0d441e46c68df49231b5ec0d8a/PrimeNumberTheoremAnd/MediumPNT.lean). [PrimeTransfer.lean](PrimeTransfer.lean) uses finite summation by parts to obtain the estimate for a triangular weight on primes. With $P(u)=u^{-2}\sum_p (u-(p-1))_+$, this gives a bounded remainder
   $$
   |(2\log u)^3 P(u)-(2\log u)^2-3(2\log u)|\le K
   $$
   for positive $u$ with $\log u\ge1$.
3. [DualPrime.lean](DualPrime.lean) rewrites the contribution of all prime powers as a weighted sum of these triangular kernels. [DualEstimate.lean](DualEstimate.lean) and [DualAverage.lean](DualAverage.lean) handle the uniform error, including small kernel arguments. [GainBounds.lean](GainBounds.lean) controls the omitted part of each series by telescoping differences of reciprocal square roots.
4. On $k/v^2\le r\le k$, write $a=\sqrt{\tau}/\sqrt v$ and $c=(3-2\beta/\tau+\log\tau-\log v+\log k-\log r)/v$. [Dual.lean](Dual.lean) bounds the error in optimizing the perturbed price by completing a square. [SecondEstimate.lean](SecondEstimate.lean) gives the row estimate
   $$
   a\sqrt r\left(2+c+O((\log v/v)^2)\right).
   $$
   The omitted budgets have small total contribution by monotonicity.
5. [Moments.lean](Moments.lean) sums this expression using differences of a function of $r$ proportional to $r^{3/2}(2+c+2/(3v))$. After normalization, this adds $1/3$ to $3/2$ and yields $11/6$. [Analytic.lean](Analytic.lean) combines the estimates. [SecondLimit.lean](SecondLimit.lean) extracts the limit.

This route differs from the continuous calculation in [Counting.md](../Structure/Counting.md). The formal proof uses finite sums and an optimization bound. The additional estimates in equations (1) and (10) of that note remain written arguments.

## Numerical check

[series_check.py](series_check.py) is an optional Python calculation. For $j\ge 1$ the gain with copy index $j$ lies between $1/(j+1)$ and $1/j$. For the tail after $m\ge 2$ terms, the corresponding integrals from $m+2$ and $m$ bound the two positive sums $\tau$ and $-\beta$. For the latter use that $-x^2\log x$ increases on $(0,1/2]$. Floating-point evaluation gives $\tau\approx 0.9771891833$, $\beta\approx-1.0240883972$, a leading constant of about $1.3180383965$, and a constant of about $2.8697898251$ in the correction. The Lean proofs use the exact series.

## Verification record

Lean 4.33.1 compiled all 32 additional modules. The [build log](lean-output.txt) includes 28 axiom reports, each limited to `propext`, `Classical.choice` and `Quot.sound`. Two linter warnings concern unused binder names. The [fresh replay](kernel-replay.txt) of `SecondOrder1189` from an empty environment returned exit status 0. The import graph includes 461 base modules, 44 structural modules and 32 second-order modules, plus their library dependencies. The earlier [structural replay](../Structure/kernel-replay.txt) also passed.

The verification run used local Mathlib objects at the pinned revision and compiled missing dependencies from source. The [dependency record](dependencies.json) includes commit identifiers and the Git blob hashes for the 14 imported PrimeNumberTheoremAnd sources and nine LeanArchitect sources. The commands below give the corresponding Lake workflow for a new checkout. The offline verification run used direct Lean invocations and an explicit library search path.

## Reproduction

Use Lean 4.33.1 and the commits in [lakefile.toml](lakefile.toml). The first two scripts build the base and structural supplement. Then prepare the additional quantitative prime number theorem dependency. Starting at the repository root, run

~~~sh
cd 1189/Proof
lake update
lake exe cache get
lake env sh check.sh
lake env sh ../Structure/verify.sh
cd ../SecondOrder
lake update
lake exe cache get
lake build PrimeNumberTheoremAnd.MediumPNT
lake env sh verify.sh
~~~

The [verification script](verify.sh) checks all three source manifests, compiles the new modules and runs the fresh checker on the combined dependency graph. The scripts assume a clean checkout. Rebuilding all dependencies from source can take considerable time.

