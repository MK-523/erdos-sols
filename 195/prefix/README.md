# A reflected order must have many inversions across every large cutoff

Use the [reflection criterion](../Mirror.md). Let $p$ be an injective rank on the positive odd integers, and suppose the folded ranks $p(|2x+1|)$ admit no weakly increasing four-term arithmetic progression in either direction. For Lean, one may extend $p$ to all naturals by doubling the ranks on odd inputs and assigning distinct odd ranks to even inputs.

**Theorem.** For every odd positive $k$ there are $0\le i<69\le j\le342$ such that
$$
p(k(2j+1))<p(k(2i+1)).
$$
In particular, no order of the first 69 pairs by magnitude can serve as the first 69 pairs of a four-term-free reflected enumeration.

For every $n\ge9600$ there is an inversion $p(2b+1)<p(2a+1)$ with $a<n\le b<6n$. For every $n$ there are at least $\lfloor n/60000\rfloor$ such inversions with **all endpoints distinct**. This does not settle the existence of reflected orders. The condition allows the first pairs to be interspersed with much larger pairs.

## The finite contradiction

Write $u(x)=\lfloor |2x+1|/2\rfloor$. Suppose an injective rank $t$ on indices has $t(i)<t(j)$ whenever $0\le i<69\le j\le342$. Only the following constraints are needed.

* Strict comparisons of distinct ranks are transitive and total.
* For every nonconstant signed progression $a,b,c,d$ with $u(a),u(b),u(c)<69$, the four ranks of the indices cannot be weakly increasing.

For the second rule, $u(d)\le342$ follows from $d=3b-2a$. If $u(d)\ge69$, the last comparison already holds by the first-window assumption. Equality of two consecutive indices also supplies the corresponding weak comparison for free.

These constraints contradict one another. The certificate contains 11,515 transitivity clauses, 2,462 progression clauses and 11,473 further deductions ending in the empty clause. Each clause negates a conjunction of strict rank comparisons. To prove a new clause, assume its comparisons. A previous clause with all but one hypothesis established forces the remaining comparison to go the other way. A previous clause with all hypotheses established gives the contradiction. The search used CaDiCaL. Replaying the proof does not invoke a solver.

## From one finite instance to every large scale

For odd $k>0$, substitute $x\mapsto kx+(k-1)/2$. This preserves progressions and multiplies the odd radii by $k$. Applying the contradiction to $t(i)=p(k(2i+1))$ proves the first claim. Taking $k=2\lfloor n/138\rfloor+1$ gives $137k<2n<139k$ and $685k<12n$ when $n\ge9600$, proving the second.

For the count, take
$$k_s=2(\lfloor n/138\rfloor+s)+1,\qquad 0\le s<\lfloor n/60000\rfloor.$$
These strides also satisfy the three inequalities. Their largest-to-smallest ratio is strictly less than $685/683$. The ratio of any two distinct positive odd multipliers up to 685, larger over smaller, is at least $685/683$. Hence an endpoint determines the stride uniquely.

## Checking

Run the following commands from this directory with Python 3 and Lean 4.33.1. The generated object file can occupy about 270 MiB. The temporary directory keeps it out of the repository.

```sh
build=$(mktemp -d)
python3 Expand.py > "$build/terms.txt"
cp Prefix.lean Hole.lean "$build/"
(cd "$build" && lean -j2 -o Prefix.olean Prefix.lean && LEAN_PATH=. lean Hole.lean)
```

[Expand.py](Expand.py) expands [trace.json.gz](trace.json.gz) into instructions. [Prefix.lean](Prefix.lean) constructs ordinary proof terms and submits them to the kernel. [Hole.lean](Hole.lean) proves the infinite deductions as `inversion`, `hole` and `many`. No evaluation axiom is used. The instructions, the expander and the SAT search are outside the trusted mathematical argument.
