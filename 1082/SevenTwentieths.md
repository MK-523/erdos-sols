# More than seven twentieths for every order from four onward

**Proposed theorem.** If $P$ consists of $n\ge4$ points in the Euclidean plane with no three collinear, then
$$
 D(P)>7n/20,\qquad D(P)\ge405n/1157.
$$
This is partial progress on [Erdős 1082(i)](https://www.erdosproblems.com/1082). The general half bound remains open in these notes.

## Proof of the strict inequality

Take a smallest counterexample, with $k=D(P)\le Cn$ for $C=7/20$.

1. By [Tail.md](Tail.md), $k>0.35032n-0.326$, so $n\le1000$ by integrality. By [Finite.md](Finite.md), $k\ge8n/23$. The proof of [Through100.md](Through100.md) excludes orders $4$ through $100$. For the two small-order inputs, [Small.md](Small.md) gives an alternative using convex equality and the planar six-distance classification.
2. Thus $101\le n\le1000$. Apply [Integer.md](Integer.md) with $C=0.35$. That note proves $0.015<t<8$ throughout this range and derives the local inequality test and the necessary corner inequality. In its proof the estimate for the largest possible $z$ can be strengthened. Every deletion of two points leaves at least four points and loses at most $2C<1$ labels, by minimality. Thus [Radius.md](Radius.md) applies, giving
$$
 z\le1+\sqrt{(n-6)t/6}.
$$
3. Each of the 143 records in [rows35.txt](rows35.txt) has the format of [Integer.md](Integer.md). For a record covering $n_0\le n\le n_1$ and $t_0\le t\le T$, the checker verifies $Z\ge1$ and $(Z-1)^2\ge(n_1-6)T/6$. It proves the local inequality up to $Z$ using [check_integer.py](check_integer.py). It checks strict positivity at all four corners with $C=7/20$ by exact rational arithmetic. For each of the 900 integer values of $n$ the union of the relevant closed intervals covers $[0.015,8]$. This contradicts the necessary inequality at the parameters of the chosen counterexample.

## Rounding the result

The positive integer $20k-7n$ is at least one. For $n\le1157$ this gives $k/n\ge7/20+1/(20\cdot1157)=405/1157$. For $1158\le n\le1177$, the only order with $20k-7n=1$ possible modulo 20 is $1177$. That case would give $k=412$, excluded by the affine bound $k>412.00064$. Otherwise $20k-7n\ge2$ suffices. For $n\ge1178$ one has $(0.35032-405/1157)n>0.326$ directly.

## Reproduction

In this directory, run the following commands in a standard Python 3.10 or later installation. Assertions must be enabled.

```sh
python3 check_tail.py
python3 check_finite.py
python3 check_23.py
python3 check_100.py
python3 check_35.py
```

The last program checks 143 records with 64,086 triangles inspected, to maximum depth 9. Its minimum corner margin exceeds $9.97\cdot10^{-7}$. Floating-point linear programs proposed the records. Their correctness uses the exact checker, which needs no solver or numerical package.

The proof builds on [Yuxuan Zhou's explicit bounds](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex), including numerical coefficients for the affine step. The main differences in the final interval certificate are integrality at the level of each label, an adjustable energy estimate, a matching argument and a separate search for interval witnesses. These are research notes for review, without a claim of priority. The checkers certify numerical inequalities and coverage. The geometric reductions and the implementation still require independent mathematical review.
