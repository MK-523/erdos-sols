# What survives the sublinear construction?

[Orbit.lean](Orbit.lean) verifies a limitation of the [sparse construction](Thin.md). Fix **any** starting integer $a$ and **any** odd integer $u$, positive or negative. For arbitrarily large $j$ the four terms beginning at $a$ with signed step
$$ h = u\,3^j $$
occur in order. In particular every starting point has infinitely many decreasing examples even though all occurrences together have sublinear count in centered boxes.

This needs only a single parity split, changing from block to block. All comparisons within each parity can be nonbinary.

## Hypotheses

The integer $\operatorname{idx}(x)$ identifies the block containing $x$. Earlier blocks precede later blocks. In block $i$, the parity $i\bmod2$ comes first. Let $R_i$ be nondecreasing integer bounds with $i<R_{i+1}$. All points in block $i$ have magnitude at most $R_{i+1}$, and every point of magnitude at most $8R_i$ has appeared by its end. These are the conditions of `Rule`. They hold for the ranking in [ThinOrder.lean](ThinOrder.lean), by `applies`.

## Proof

Take a large index $i$ of the parity opposite to $a$, with $a$ in a strictly earlier block and $a+u$ already present by block $i$. Since this prefix is finite, there is a first exit of the sequence $a+u3^j$ from it. For the step $h=u3^j$ just before the exit, $b=a+h$ is present and $d=a+3h$ is absent.

We have $|a|\le R_i$ and $|d|>8R_i$, so $|h|>7R_i/3$. Both $b$ and $c=a+2h$ have magnitude greater than $R_i$. Thus $b$ lies in block $i$. Because $a,b$ have magnitude at most $R_{i+1}$, both $c$ and $d$ appear by block $i+1$.

If $c$ is in block $i$, the preferred parity puts $b$ before $c$. If $c$ is in block $i+1$, the new preferred parity puts $c$ before $d$. In either case the four terms are ordered, and $|h|$ is arbitrarily large.

The proof works whenever the indicated parity switch occurs arbitrarily far out. If both parities occur infinitely often as priorities, there are infinitely many switches in both directions. For fully binary blocks with every child preference alternating, the same argument on the residue of $a$ modulo $2^{\nu_2(u)}$ also works for even nonzero $u$. That last observation is a written extension. The Lean statements `forced` and `survivors` cover all odd signed $u$ under the stated alternating root rule.

If the first parity instead eventually stops changing, the [two-block obstruction](Cross.md) applies whenever the favored class in the following block also has a split modulo four. Neither argument requires fixed cutoff shapes.
