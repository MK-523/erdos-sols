# Erdős 1189 · Scope of the minimum theorem

**Finding.** The [base proof](https://github.com/MK-523/erdos-sols/tree/80c33af68de272c8aa5af5013acc12e335d2e667/1189/Proof) matches the minimum question in [Erdős, 1980, p. 95](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=7) and [Formal Conjectures, part ii](https://github.com/google-deepmind/formal-conjectures/blob/573f52e92af7af89f2d5edb40592f00a0f971517/FormalConjectures/ErdosProblems/1189.lean#L43-L116). The final declarations require no unproved construction or density hypothesis. This is an AI-assisted statement audit, separate from priority review.

## Quantifiers

`Exact.lean` takes distinct moduli greater than one. An assignment covers every integer, including negative integers. Each proper subset gets a fresh existential choice of residues inside the negation. Validity passes to subsets, and coverage of zero makes the set nonempty. Consequently `S.sup id` is its actual largest element. `IsLeast` requires attainment and optimality.

[Balister et al.](https://arxiv.org/abs/1904.04806) study minimal systems of assigned congruences. For prior work on the distinction, see [Benyovszky’s threshold theorem](https://doi.org/10.5281/zenodo.25344241). The following example illustrates it with twelve moduli. The residues are listed in the corresponding order.

$$
\begin{aligned}
d&=(2,3,5,6,8,10,15,20,24,40,60,120),\\
a&=(0,0,0,1,1,1,2,3,11,13,29,119).
\end{aligned}
$$

The classes cover and have respective private points $(4,27,5,7,113,71,47,23,59,53,29,119)$. Delete moduli $40$ and $120$, change the residues modulo $24$ and $60$ to $5$ and $59$, and coverage returns. I checked both covers and all private points over the common period $120$ by direct enumeration.

## Construction and limit

- In `JointLimit.lean`, `physical_rows` and `dense_rows` discharge the intermediate conditions. `SharpAttach.lean` quantifies over arbitrary survivors and assignments. `Attach.lean` transfers necessity to distinct integer moduli. `SharpFill.lean` fills every intermediate integer size.
- For each fixed $0<\varepsilon<(1-\log 2)/2$, `full_interval` gives **every** integer size in $[\varepsilon x,(1-\log 2-\varepsilon)x]$ for all sufficiently large integer $x$. The maximum is **at most** $x$. The threshold may depend on $\varepsilon$.
- `FullWindow.upper` rounds $k/(1-\log 2-\varepsilon)$ upward, using a sufficiently small fixed $\varepsilon$. The sieve lower bound in `SharpLower.lean` gives the other direction. No monotonicity of $m(k)$ is assumed. `minimum_result` proves $m(k)/k\to 1/(1-\log 2)$ for the exact expression, whose intermediate values can be enormous.

## Reproducible statement check

[Catalog1189.lean](Catalog1189.lean) proves that the two formulations give the same count and the same set of largest moduli. It derives both extrema and transfers the sharp limit to the recurrence. The check uses local definitions corresponding to the predicates in the linked catalog. It leaves the upstream conjecture file untouched.
