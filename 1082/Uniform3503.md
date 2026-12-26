# A uniform bound of more than 0.3503n

**Proposed theorem.** For any set of $n\ge4$ planar points with no three on a line,
$$
 D(P)>\max\{0.3503n,\ 0.35064n-0.32\}.
$$

The second estimate is [Shifted.md](Shifted.md). To prove the first, take a smallest counterexample with $C=0.3503$. For $4\le n<177$ we have $\lfloor Cn\rfloor=\lfloor7n/20\rfloor$, so [SevenTwentieths.md](SevenTwentieths.md) suffices. For $n\ge942$ use $(0.35064-C)n>0.32$. Thus $177\le n\le941$.

The reduction of [Integer.md](Integer.md) applies with $\alpha\le C$ and deletion coefficient $C$. The upper bound on $z$ from [Radius.md](Radius.md) applies because deleting two points cannot lose a distance. We still have $1/23\le\epsilon\le0.06$ and in fact
$$
 H+U+\Delta\le0.1527+3/177<0.17.
$$
The small-$t$ argument with $\alpha\le0.351$ in [Affine.md](Affine.md) gives $t>0.015$.

For the upper bound use $H\le0.1527+(3-Z_*^2)u$ with $Z_*=\max_d(3-m_d)_+$. If $Z_*\le\sqrt3$, then $(2+16CZ_*)H\le(2+16C\sqrt3)0.17<2.753$. Otherwise bound it by
$$
 (2+16CZ_*)(0.1527+(3-Z_*^2)/941).
$$
This increases up to $Z_*=3$, where its value is less than $2.753$. Also $16H\sqrt{CU}\le16(2\cdot0.17/3)\sqrt{0.17C/3}<0.256$. Thus the necessary quadratic inequality from [Integer.md](Integer.md) yields
$$
 0.247 V^2\le0.256 V+0.17(2.624),\qquad V=\sqrt t/L.
$$
This forces $V<2$ and $t<8$.

Use the same local inequality and moment estimate as in [Shifted.md](Shifted.md) with the finite upper bound $z\le Z$ and the substitution $\alpha\le C$ in the corner expression. Each record in [rows3503.txt](rows3503.txt) gives $n_0,n_1$ followed by the fields of [shifted.txt](shifted.txt), starting with the shift $s$. The checker requires $(Z-1)^2\ge(n_1-6)T/6$ and $Z\ge1$. It verifies the strict corner inequalities, all the polynomial inequalities and the coverage of $[0.015,8]$ for every integer $n$ from 177 through 941. This excludes every remaining possibility.

Run `python3 check_3503.py` after verifying the inputs of [Shifted.md](Shifted.md). It inspects 121,438 triangles across 143 records to depth at most 14, with minimum corner margin exceeding $0.00000241$. The proof uses a fresh family of interval records. The earlier [0.3501 bound](Uniform.md) is not needed as an input.
