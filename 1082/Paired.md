# Pairing the two directions in the radial truncation

**Proposed theorem.** Every set of $n\ge2$ planar points with no three collinear satisfies
$$
 D(P)>\frac{353}{1000}n-\frac13.
$$
This computer-assisted partial result on Erdős 1082(i) uses the derivation of [Coupled.md](Coupled.md) with a stronger variance estimate and separate exact certificates. It does not require the earlier numerical bounds.

## Reduction

Use §§1–2 of that note with $C=353/1000$. A least counterexample has $\alpha=k/n\le C-u/3$ and $H\le9C-3=177/1000$. The same witness count gives $k\ge n/3$, whence $n\ge17$ as $16(3C-1)<1$. Retain the tail estimate and $w_{xd}=\min(d^2,9|x|^2/4)$. The old estimate of the discarded part used only one ordering of each pair. Here we use both orderings and average an inner product.

For independent sites $x,y$, write $f=|x|^2$, $g=|y|^2$, $D=|x-y|^2$ and $A=9/4$. We claim
$$
 f(D-Af)_+ + g(D-Ag)_+
 \le \frac94 fg-\frac54\sqrt{fg}\ x\cdot y. \tag{1}
$$
If $fg=0$ both sides vanish. Otherwise divide by $fg$ and put $q=(x\cdot y)/\sqrt{fg}$. The left side is convex in $q$ and the right side is affine. Check the endpoints.

* At $q=1$ at most one part is positive, since $D\le\max(f,g)$. Either term after division is at most one, by $D=f+g-2\sqrt{fg}$.
* At $q=-1$, a single positive term after division is at most $9/5$ by $D\le9f/4+9g/5$ and its reversal. When both terms are positive, put $v=(f+g)/\sqrt{fg}\ge2$. Their sum after division is $2+2v-(5/4)(v^2-2)$, decreasing for $v\ge2$ and at most $7/2$.

The endpoint bounds are $1$ and $7/2$, proving (1). Independence gives $\mathbb E[\sqrt{fg}\ x\cdot y]=|\mathbb E[|x|x]|^2\ge0$, so
$$
 \mathbb E f(D-Af)_+\le9/8.
$$

As $\langle m w\rangle\le2$ and $\mathbb E f D=2+t$, the weighted row inequality becomes $[f(a-m)w]\ge t-9/8$. All estimates on the square of the cap in §2 are unchanged. Therefore, if $t\ge149/20$,
$$
 \left(\frac{t-9/8}{1+t}\right)^2
 \le (9C-3)\left(8C(1+(9/16)^4)+\frac{16(C-1/3)}{17(1+t)}\right).
$$
The left side is increasing and exceeds $0.560$ at $149/20$. The right side decreases and is below $0.551$ there. This proves $0\le t<149/20$.

## Certificate

Apply §§3–5 of [Coupled.md](Coupled.md) verbatim with the new $C$, the corners $u=0,1/17$ and this shorter variance range. The [45 records](paired.txt) use the same format. To find them, we shortened several old intervals at their lower ends and tried midpoints of adjacent coefficient vectors on the resulting gaps. An interpolated vector need not preserve the polynomial inequality when the upper endpoint changes. Each new record therefore undergoes the entire local check.

Run **node check_paired.cjs**. The [driver](check_paired.cjs) verifies the cutoff comparison by integer arithmetic and invokes the [common checker](check_coupled.cjs). The V8 computation with the repository inputs inspected 298,023 boxes to maximum depth 21. The minimum corner margin in (8), multiplied by $10^8$ and rounded down, was 111. All intervals join, and the strictly positive lower bounds contradict the necessary inequality (8).

The computation verifies the algebraic inequalities and coverage. The passage from point sets to those inequalities is a written proof for review.
