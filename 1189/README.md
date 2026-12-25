# Erdős 1189 · Minimum of the largest modulus

A finite set $S$ of distinct integers greater than one is a **covering set** if one can choose one residue modulo each member so that the resulting classes cover all integers. It is **irreducible** if no proper subset covers, even after choosing all residues anew. Let $m(k)$ be the minimum of $\max S$ over irreducible sets of size $k$.

## Main results

The feasible sizes are exactly $k\ge 5$. With natural logarithms, the sharp asymptotic is

$$
\boxed{\displaystyle m(k)\sim\frac{k}{1-\log 2}}\qquad
\frac{1}{1-\log 2}=3.258891353\ldots
$$

The proof gives a stronger statement about attainable sizes. For fixed $0<\varepsilon<(1-\log 2)/2$ and every sufficiently large $x$, **all integers** between $\varepsilon x$ and $(1-\log 2-\varepsilon)x$ occur as sizes of irreducible subsets of $\{2,\ldots,x\}$.

There is also a fixed arithmetic expression for the exact value at every admissible size. Its [462 binary operations](Proof/FixedStraight.lean) act on unbounded integers and include bitwise operations. The [three-operation construction](Proof/SharedFormula.lean) produces a single expression tree using $k$, $2^x$, truncated subtraction, and floor division by positive integers. The expression encodes the finite search space in its digits. Its intermediate integers exceed practical storage even at $k=5$.

[**Minimum1189.lean**](Proof/Minimum1189.lean) defines `E1189.minimumTree`. The central theorem `E1189.minimum_result` proves that every division is valid, that the tree evaluates to precisely the attained minimum when it exists, and that the same function has the limit above. No eventual monotonicity assumption is used.

## Exact values with Lean proofs

| $k$ | $m(k)$ | Proof |
|---|---:|---|
| 5 | 12 | [Exact](Proof/Exact.lean) |
| 6 | 24 | [Exact](Proof/Exact.lean) |
| 7–8 | 36 | [Values](Proof/Values.lean) |
| 9–10 | 30 | [Values](Proof/Values.lean) |
| 11–14 | 36 | [Values](Proof/Values.lean) |
| 15 | 45 | [MoreValues](Proof/MoreValues.lean) |
| 16 | 48 | [MoreValues](Proof/MoreValues.lean) |
| 17–23 | 56 | [Value17](Proof/Value17.lean), [FiveValues](Proof/FiveValues.lean) |
| 24–25 | 60 | [Value24](Proof/Value24.lean), [Value25](Proof/Value25.lean) |

The drop from $m(8)=36$ to $m(9)=30$ shows why monotonicity in the number of moduli would be a problematic shortcut.

## Reading guide

- [Asymptotic proof](SharpLimit.md) describes the obstruction, the construction, the interval theorem and another exact expression by inclusion–exclusion.
- [Exact formula](Formula.md) gives the arithmetic operations and the proof that the digit tests enforce the correct quantifiers.
- [Definitions](Proof/Exact.lean) use finite sets of natural-number moduli and integer residues. [Explicit1189](Proof/Explicit1189.lean) expands the minimum property into quantifiers over every integer and reassignment.
- [Verification](Verification.md) identifies the toolchain, the proof dependencies and the recorded checks.

## Reproduce

From this directory with Lean's version manager installed, run

~~~sh
cd Proof
lake update
lake exe cache get
lake env sh check.sh
~~~

The optional Python checks require only the standard library. Run `python3 audit.py` and `python3 test_formula.py` in `Proof`. Do not evaluate the full packed formula numerically.

## Scope

[Erdős problem 1189](https://www.erdosproblems.com/1189) has several parts. This directory focuses on the **minimum** of the largest modulus. The [problem review](https://erdosproblems.ai/wiki/problems/covering_systems/E1189) and [Paratelligent Research Agent and Jeff Pickhardt](https://paratelligent.com/research/papers/irreducible-covering-sets-a-solution-of-erds-problem-1189-N4zQ0x6W) give context. Other related work includes [Snyder’s Lean development](https://erdosproblems.ai/wiki/problems/covering_systems/E1189/claims/2026_07_13_snyder) and [Öztürk’s preprint](https://doi.org/10.13140/RG.2.2.16138.63684). The latter’s exact computations through size 19 concern the maximum reciprocal sum, a different extremum.

The arithmetic representation encodes all possible choices and leaves the structure of optimal sets to further study. The proofs are AI-assisted. No priority, independent peer review or change to the public status of the problem is claimed.
