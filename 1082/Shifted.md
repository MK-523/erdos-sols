# A mixed moment for the two endpoints

**Proposed theorem.** For every $n\ge4$ and every set of $n$ points in the Euclidean plane with no three collinear,
$$
 D(P)>0.35064n-0.32 .
$$

We give a refinement of [Affine.md](Affine.md). It uses the same integral degree inequalities as [Integer.md](Integer.md), now with a different moment constraint. It depends on the result of [SevenTwentieths.md](SevenTwentieths.md).

## The shift

Use all the notation of [Tail.md](Tail.md). Put $\Lambda=|x-y|^2-2=r_x+r_y-2x\cdot y$, including on the diagonal. Since $x,y$ are independent, $\mathbb E r_x=0$ gives
$$
 \mathbb E[r_x r_y\Lambda]=-2|\mathbb E[r_x x]|^2\le0.
$$
For each $s\ge0$ we therefore have
$$
 \left\langle m(q^2-1-2p+s\lambda)_+^2\right\rangle
 \le \mathbb E (r_xr_y+s\Lambda)^2
 \le t^2+2s^2(t+2). \tag{1}
$$
Indeed $q^2\le\mathbb E[f_x f_y\mid d]$ by Jensen and Cauchy–Schwarz, so the expression inside the positive part is at most $\mathbb E[r_x r_y+s\Lambda\mid d]$. Apply the increasing convex function $x\mapsto(x_+)^2$, average, and restore the nonnegative diagonal terms. The last inequality uses the sign just proved and $\mathbb E\Lambda^2=2t+2L^2\le2t+4$.

## Applying the certificate

Take $C=0.35064$, $J=0.32$ and a least counterexample. Since $500(C-7/20)=J$, [SevenTwentieths.md](SevenTwentieths.md) gives $n>500$. Now $\alpha\le C-Ju$ and $H+U+\Delta\le9C-3+(3-9J)/500<0.156$. The deletion argument for [Affine.md](Affine.md) works unchanged, since $3C<1+J$. Its small-$t$ comparison applies, and $C(9C-3+(3-9J)/500)<(4/17)^2$ gives $t<64$ as before.

Use [Integer.md](Integer.md), equation (1), with $q^2-1-2p+s\lambda$ in place of $q^2-1-2p$. In the necessary corner inequality make exactly the following substitutions.

* Replace the upper bound for $\alpha$ by $C-Ju$, preserving the factor $C$ in the deletion term.
* Replace $\eta t^2$ by $\eta(t^2+2s^2(t+2))$, by (1).

These changes preserve affine dependence on $u$ and concavity in $t$. The local proof by tangent minorants still works because the added $s\lambda$ is independent of $m$ and of $t$. The records in [shifted.txt](shifted.txt) prepend $s$ to the format of [Affine.md](Affine.md), with the same denominator $10^8$ throughout. In [check_shift.py](check_shift.py) the mixed term from $s\lambda$ in a polarized quadratic uses the average of its two vertex evaluations in homogeneous form, with the factor of two incorporated in the integer scaling. The divisibility check ensures the coefficient is exact. Rounding in the routines for selecting weights and tangents affects only which valid minorant is tried.

Run `python3 check_shifted.py` with assertions enabled. The checker examines the entire quadrant, verifies the corner signs for $0\le u\le1/500$, and checks coverage of $[0.015,64]$. It inspects 49,936 triangles across 30 records, at maximum depth 12, with minimum corner margin greater than $0.00019654$. These inequalities contradict a least counterexample. This is a computer-assisted argument for review.
