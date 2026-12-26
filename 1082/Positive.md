# Separating the positive part of the radial variance

**Proposed theorem.** Every set of $n\ge4$ planar points with no three collinear determines
$$
 D(P)> \frac{1757}{5000}n-\frac13=0.3514n-\frac13
$$
distinct positive distances. This is a computer-assisted argument for review.

## The common parameter

Use [Tail.md](Tail.md) with $k=D(P)$, $\alpha=k/n$, $u=1/n$. The centroid is zero and $\mathbb E|x|^2=1$. Put $r_x=|x|^2-1$ and $t=\mathbb E r_x^2$. If $t=0$ each distance from a fixed point occurs at most twice on the circle. Otherwise put
$$
 s=\mathbb E (r_x)_+^2/t\in[0,1].
$$
Take a least counterexample with $C=0.3514$. By [Diameter.md](Diameter.md), $n>333$ since $333(C-0.3504)\le1/3$. We have $\alpha\le C-u/3$ and $H+U+\Delta=9\alpha-3+3u\le9C-3$.

For each label $d$ write $z=d^2/4$ and $v=(z-1)_+$. For $y\ge0$ delete the $j$ points with $r_x>y$. No pair left can have $v>y$ by the triangle inequality. With at least four survivors, minimality gives $\#\{d:v>y\}\le Cj$. Otherwise one positive distance is at most two since the mean squared distance over ordered distinct pairs is $2n/(n-1)$. Thus the count is at most $k-1\le Cn-1/3-1\le C(n-3)\le Cj$. Integrating against $2y\,dy$ gives
$$
 \langle v^2\rangle\le Cst,\qquad \langle b\rangle=\frac1n\sum_{d>0} b_d . \tag{1}
$$

## An extra degree inequality

Fix a label and write $X=a_{xd}-3$ where $a_{xd}$ is the number of points at distance $d$ from $x$. Write $\mu=\mathbb E X=m-3$, $\nu=\mathbb E Xr_x=mp$ and $W=\mathbb E X^2$. Subscripts $+$ and $-$ denote the nonnegative positive and negative parts. For $0\le\theta<1$, integrality gives $X_-^2\ge X_-$, so
$$
 W+\theta\mu\ge\mathbb E[X_+^2+(1-\theta)X_-^2].
$$
Since $Xr_x\le X_+(r_x)_++X_-(r_x)_-$, Cauchy–Schwarz on these two components gives
$$
 \nu_+^2\le (W+\theta\mu)t\left(s+\frac{1-s}{1-\theta}\right).
$$
On $l\le s\le b_*$ we therefore have $M\le tW$ for
$$
 M=\max\left\{m^2p^2+t(m-3)^2,\ t(3-m),\ t(m-3),\
 t\theta(3-m)+\frac{1-\theta}{1-l\theta}m^2p_+^2\right\}. \tag{2}
$$
The first three terms are from [Integer.md](Integer.md). The last term is dominated by the first when $m>3$, so the maximum is nondecreasing in $t$ for all $m\ge0$. Averaging gives $\langle M\rangle\le t(H+U)$.

## The local and global tests

Use $p=z+\ell-1$, $q=\ell-z$, $\lambda=4z-2$ and $\psi=q^2-1-2p+\sigma\lambda$. Each record consists of the following entries divided by $10^8$,
$$
 (l,b_*,\theta,\sigma,A,t_0,T,Z,h,a,b,c,e,f,G,\kappa,\eta).
$$
Take $\gamma=G/t_0$. Over $t_0\le t\le T$, for all $m,z,\ell\ge0$, check
$$
 m^2q^2+\gamma M+16\kappa v^2+\eta m\psi_+^2
 \ge h+m(a+b\lambda+c\lambda^2+ep+fp\lambda). \tag{3}
$$
By (2) it suffices to check $t=t_0$. Average (3) as in [Integer.md](Integer.md) with (1) and the signed endpoint estimate of [Shifted.md](Shifted.md). Write $\chi=2$ if $c\ge0$ and $4$ otherwise, $x=\gamma t$, and let $\Pi$ be the energy penalty in [Integer.md](Integer.md). A counterexample requires
$$
\begin{aligned}
0\ge {}& h(C-u/3)+a(1-u)+2bu+c(\chi+2t-4u)+ft\\
&-x(9C-3)-16\kappa Cb_*t-\eta(t^2+2\sigma^2(t+2))-1+3u-\Pi .
\end{aligned}
$$
Here $h-9x\le0$ permits substitution of the upper bound for $\alpha$. The right side is affine in $u$ and concave in $t$ separately. Its four corner values on $[0,1/333]\times[t_0,T]$ are strictly positive for every record.

For the variance range use the small-$t$ argument in [Integer.md](Integer.md). We have $1/23\le3\alpha-1+u\le0.06$. With $\alpha\le0.352$, the bounds $0.06+\sqrt{0.352(0.18)}<0.312$ and $1.5-1/(46\cdot0.352)<1.44$ apply. At $t\le0.015$ the final upper bound is
$$
0.18+0.09+1.44^2(0.352)/5+0.0225+0.123(0.425)<1/2,
$$
a contradiction. For the other end, [Affine.md](Affine.md) gives $\sqrt t\le\sqrt{(9C-3)C}(2+4\sqrt t)$, and $\sqrt{(9C-3)C}<12/50$ implies $t<144$.

## Reproduction

The [local checker](check_positive.py) uses the projective triangles of [Affine.md](Affine.md), including the unbounded region $z\ge Z$. It replaces (2) by a convex combination of the four branches with weights of denominator $S=10^8$. If a triangle has a vertex with negative homogeneous $p$, it discards the nonnegative $p_+^2$ bonus in the fourth branch. Otherwise $p_+^2=p^2$ throughout. It minorizes $\psi_+^2$ by $2j\psi-j^2$ with $j\ge0$ of denominator $J=10^6$. Thus the left side minus the right side of (3) is bounded below by a quadratic $A_m m^2-B_m m+D_m$ with $A_m\ge0$. The homogeneous quartic test of [Integer.md](Integer.md) proves $D_m\ge0$ and $4A_mD_m\ge(B_m)_+^2$. For the integer representations $l_i=Sl,\theta_i=S\theta$, the scaling of $B_m,D_m$ is $2SJ^2Q$ with $Q=S(S^2-l_i\theta_i)$. That of $A_m$ includes a further factor $St_0$. Floating point only suggests weights. Integer checks enforce divisibility, admissibility and the final polynomial tests.

Run **python3 check_split.py** with assertions enabled after the prerequisites of [Diameter.md](Diameter.md). The [driver](check_split.py) checks coverage for every interval between consecutive endpoints in $s$, using the union of the corresponding intervals in $t$. It checks both sets of records.

| Records | Coefficient | Lower bound on $n$ | Upper bound on $t$ | Triangles inspected | Maximum depth | Minimum corner margin exceeds |
|---|---:|---:|---:|---:|---:|---:|
| [54](positive.txt) | 0.351 | 501 | 100 | 77,440 | 14 | 0.0000077888 |
| [127](positive4.txt) | 0.3514 | 334 | 144 | 217,448 | 16 | 0.0000148645 |

The first run uses $500(0.351-0.3504)\le1/3$ and $\sqrt{(9C-3)C}<10/42$ at $C=0.351$. The second run proves the stated estimate independently of the first. These checks establish the numerical part. The geometric and averaging arguments above require mathematical review.
