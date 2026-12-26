# A constraint on every putative counterexample

Suppose the rank function $t:\mathbb Z\to\mathbb N$ is injective and has no four distinct terms in arithmetic progression whose ranks are strictly increasing. The common difference can have either sign. Fix a center $s\in\mathbb Z$.

**Theorem.** For every sufficiently large positive integer $k$, there are nonzero integers $a,b$ of absolute value at most $64$ with
$$
2|b|\ge 7|a|,\qquad t(s+kb)<t(s+ka).
$$
In particular an inversion by a factor of at least $7/2$ must occur at arbitrarily large radii. This leaves open whether a counterexample can exist.

## Reduction to a finite order

Only finitely many values have rank at most $t(s)$. Choose $k$ larger than all their distances from $s$. Then $u(j)=t(s+kj)$ has $u(0)<u(j)$ for every nonzero integer $j$. The affine change of variables preserves progressions and injectivity. Restrict $u$ to the interval $[-64,64]$.

If the theorem fails at this scale, $u(a)<u(b)$ whenever $a\ne 0$ and $7|a|\le 2|b|$. Combining these comparisons with transitivity and four-term avoidance gives a contradiction, as certified below. All assumptions in the finite calculation follow from this paragraph and the preceding one.

## Certificate

Run `python3 CheckRadial.py` beside `RadialProof.jsonl`. The checker uses the Python standard library. It treats each pair $[x,y]$ as the comparison $u(x)<u(y)$ and a list of pairs as a disjunction. Each line of the proof is a clause and a list of references to earlier clauses, numbered from zero.

For a clause without references, the checker verifies one of three elementary facts.

* A nonzero point comes before a point at least $7/2$ times as far away.
* A strict order contains no directed triangle.
* There is no increasing chain of comparisons along a four-term progression. For a progression starting at zero the first comparison may be omitted, since zero comes first.

For any other clause the checker assumes its negation, reversing each comparison by totality and injectivity. It reads the referenced clauses in sequence. If all but one comparison in a clause have been ruled out, the remaining one must hold. A clause with all comparisons ruled out yields the desired contradiction. The final line proves the empty disjunction. A SAT solver found the deductions. No solver is needed to replay them.

## Lean verification

`RadialSeven.lean` proves the full $7/2$ theorem above. Its theorem `Erdos195.RadialSeven.every_large_scale` works for either sign of the scale. It verifies the finite deductions directly and proves the reduction for every center. Run `lean RadialSeven.lean` with Lean 4.33.1. No SAT solver or certificate file is required for this check.

`StrongRadial.lean` proves the weaker lower bound $37/12$ for arbitrarily large radii from center zero. It contains direct proof terms extracted from a separate finite search. `Distortion.lean` gives a shorter algebraic proof of every rational lower bound up to $1+\sqrt2$. The Lean proofs require only the standard library. The Python checker provides a separate replay of the finite $7/2$ certificate.

## A strict improvement by a coloring argument

Here is a further written consequence. Let $W$ be the least length forcing a monochromatic four-term progression in every coloring with 36 colors, finite by [van der Waerden's theorem](https://mathworld.wolfram.com/vanderWaerdensTheorem.html). Then the necessary inversion factor may be increased to
$$\frac72\left(1+\frac1W\right).$$

Fix $s$ and any sufficiently large $k>0$. Apply the theorem at each scale $ik$, $1\le i\le W$, choosing witnesses $a_i,b_i$. Color $i$ by $a_i$. There are at most 36 colors since $1\le|a_i|\le\lfloor 128/7\rfloor=18$. Take a monochromatic progression $i_1<i_2<i_3<i_4$ with common color $a$. The integers $s+aki_j$ form a nonconstant progression, so their ranks cannot all increase. At some adjacent indices $i<j$ in this progression the later rank is smaller. Consequently
$$t(s+b_jkj)<t(s+akj)<t(s+aki).$$
The ratio about $s$ is $|b_j|j/(|a|i)\ge(7/2)(1+1/W)$. The new coefficients are at most $64W$ in magnitude. This argument gives a fixed positive improvement without assigning a numerical value to $W$. Only the underlying $7/2$ theorem is asserted here as Lean-verified.
