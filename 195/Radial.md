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

## Separate Lean results

`StrongRadial.lean` proves the weaker lower bound $37/12$ for arbitrarily large radii from center zero. It contains direct proof terms extracted from a separate finite search. `Distortion.lean` gives a shorter algebraic proof of every rational lower bound up to $1+\sqrt2$. The Lean proofs require only the standard library. The $7/2$ certificate above was checked separately in Python.
