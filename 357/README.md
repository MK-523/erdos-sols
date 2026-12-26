# Erdős 357 · Distinct consecutive sums

For [problem 357](https://www.erdosproblems.com/357), a valid list is a strictly increasing sequence of positive integers at most $n$ whose nonempty consecutive blocks all have different sums. Let $f(n)$ be the largest possible length and $V(n)$ the number of valid lists, including the empty one.

**Status.** The arguments here do not prove $f(n)=o(n)$ or $V(n)^{1/n}\to1$. The two conclusions are equivalent by [ListEntropy.lean](ListEntropy.lean). [Finish.lean](Finish.lean) proves both conclusions conditional on the fourth-moment estimate below. The open estimate is a proposition in Lean and is passed explicitly to the theorem as an argument.

## 1. A single fourth moment

Take $1\le a_1<\cdots<a_m\le n$, let $S_0=0$ and let $S_j$ be the first $j$ terms' sum. Put
$$
 q=2mn+1,\qquad M=m+1,\qquad
 F(r)=\sum_{j=0}^m \exp(2\pi i rS_j/q).
$$
Fix any positive integer $d$. The missing estimate, called **Target** in Finish.lean, asks whether for all sufficiently large $n$ and every such list with $dm>n$,
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4
 \ \ge\ \left(2-\frac1{2d}\right)M^2. \tag{1}
$$
Here the quantifier ranges over strictly increasing lists without any validity assumption. The family of estimates for every fixed $d$ suffices.

**Why it would work.** Orthogonality identifies the fourth moment including frequency zero with the number of ordered quadruples satisfying
$$
 S_i-S_j=S_k-S_l.
$$
Congruence implies equality because the absolute difference between the two sides is at most $2mn<q$. If the list is valid, every positive difference has exactly one representation when it occurs, and the same holds for negative differences. There are $M^2$ equalities of zero differences and $M(M-1)$ equalities of identical nonzero differences. Therefore
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4=2M^2-M-\frac{M^4}{q}.
$$
If $dm>n$, then $q<2dM^2$ and the right side is strictly below (1). Thus (1) would force $dm\le n$ for every valid list at all sufficiently large $n$. This holds for every fixed $d$, giving $f(n)=o(n)$. The equivalence in ListEntropy.lean then gives subexponential growth, with the empty list providing the lower bound one for the growth base.

**How demanding is (1)?** For any list, if $r(s)$ counts its consecutive representations of $s>0$, the exact general identity is
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4=
 2M^2-M-\frac{M^4}{q}+2\sum_{s>0}r(s)(r(s)-1).
$$
A single collision would give a positive last term. The proposed lower bound is more demanding. For $m\ge\delta n$ choose $d>2/\delta$. Then $M^2/q\ge\delta/2$, so (1) would imply $\sum_s r(s)(r(s)-1)\ge\delta M^2/8$. A proof of (1) would give a quantitative abundance of collisions. The identity itself cannot establish (1).

**The available elementary estimate.** Parseval and Cauchy–Schwarz give only
$$
 \frac1q\sum_{r=1}^{q-1}|F(r)|^4
 \ \ge\ \frac{(qM-M^2)^2}{q(q-1)}.
$$
At fixed positive density this is $(1-o(1))M^2$, leaving a substantial gap. This lower bound uses distinct marks. A stronger proof must bring in a property beyond mere distinctness. A property available here is $S_{i+2}-2S_{i+1}+S_i\ge1$ at every position.

**Lean scope.** Finish357.valid_cap proves the upper bound sufficient for contradiction, allowing the slack $M$. Finish357.sufficient proves the implication to Count357.Sublinear. Finish357.finish proves the implication to the Mathlib little-o statement and Count357.Subexponential. Finish357.Target is defined as a proposition, never postulated as an axiom. No proof of Target is present.

## Reproduction

Run **sh replay.sh** to set up the pinned dependencies and compile the eleven Lean files. With the matching Lean binary and compiled Mathlib already on the search path, run **sh replay.sh --prebuilt**. [Replay.txt](Replay.txt) records the local check with warnings treated as errors.
