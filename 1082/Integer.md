# Exploiting integrality of the local degrees

**Claim.** Every set of $n\ge4$ points in the Euclidean plane without a collinear triple satisfies $D(P)>0.349n$.

Take a least counterexample to $k=D(P)>Cn$ for $C=0.349$. The arguments below also apply with $C=0.35$ whenever $101\le n\le1000$. By [Through100.md](Through100.md) and the affine bound $k>0.35032n-0.326$ we have $101\le n\le246$ for $C=0.349$.

## Bounds on the radius variance

Use the definitions of [Tail.md](Tail.md), $\alpha=k/n\le C$ and $u=1/n$. By [Finite.md](Finite.md),
$$
 1/23\le\epsilon=3\alpha-1+u\le0.06,\qquad H+U+\Delta=3\epsilon\le0.18.
$$
By minimality the loss of labels on deleting $j$ points is at most $Cj$ if four or more points remain. In deleting the points with $r_x>s\ge0$, three survivors have centered radii summing to less than $-(n-3)s$. At least one has $r_x<-s$, and the loss is at most $k-1\le C(n-2)$. With two survivors the same loss bound suffices and with one all points have $|r_x|>s$. Thus $\langle(z-1)_+^2\rangle\le Ct$ by integration. No two-point deletion loses any label, so the five-point argument in [Through100.md](Through100.md) gives $z\le1+\sqrt{(n-5)t/5}$.

We show $0.015<t<8$. Put $g=(3-m)_+$ and $G_*=\langle g\rangle$. Then $2G_*\le\epsilon+\sqrt{\alpha U}\le0.312$. By Cauchy–Schwarz and monotonicity of $3x-x^2/\alpha$ up to $3\alpha/2$,
$$
 \langle gm\rangle\le 3G_*-G_*^2/\alpha
 \le 1.5\epsilon+(1.5-\epsilon/(2\alpha))\sqrt{\alpha U}-U/4
 \le0.09+1.44\sqrt{0.35U}-U/4.
$$
Retain $\langle gm\rangle$ in the small-$t$ energy comparison of Section 2 of [Tail.md](Tail.md). We obtain
$$
 \tfrac12\le\Delta+\langle gm\rangle+1.5t+\sqrt t(\sqrt\Delta+2\sqrt{UH}).
$$
Use $\Delta\le0.18-U$ and $\sqrt\Delta+2\sqrt{UH}\le\sqrt\Delta+0.18-\Delta\le\sqrt{0.18}$. For $t\le0.015$ completing the square in $\sqrt U$ bounds the right side by $0.18+0.09+1.44^2(0.35)/5+0.0225+0.123(0.425)<0.5$.

Put $Z_*=\max_d g_d$ and $V=\sqrt t/L$. As in [Finite.md](Finite.md), Section 2, take $\beta=C$ and use $G_*$ directly. From $t\le H\langle\lambda^2\rangle$ and the bound on $3\langle\lambda^2\rangle$,
$$
 [3-(2+16Z_* C)H]V^2
 \le 16H\sqrt{CU}\,V+H(2+4G_*).
$$
Since $U\ge u Z_*^2$, we have $H\le0.15+(3-Z_*^2)u$. For $Z_*\le\sqrt3$, use $H\le0.18$. For $\sqrt3<Z_*\le3$, use $u\ge0.001$ and the fact that $(2+5.6x)(0.153-0.001x^2)$ increases on this range up to $2.7072$. Also $16H\sqrt{CU}\le16(0.12)\sqrt{0.35(0.06)}<0.28$ by maximizing under $H+U\le0.18$. Thus $0.2928V^2\le0.28V+0.18(2.624)$, forcing $V<2$ and $t<8$.

## An inequality on a single label

Use $p=z+\ell-1$, $q=\ell-z$ and $\lambda=4z-2$. At a fixed label, the integral degree $a_{xd}$ satisfies $(a_{xd}-3)^2\ge|a_{xd}-3|$. The covariance estimate in (2) of [Tail.md](Tail.md) also holds before summation. Thus
$$
 M=\max\{m^2p^2+t(m-3)^2,\ t|m-3|\}\le t\,\mathbb E_x(a_{xd}-3)^2,\qquad
 \langle M\rangle\le t(H+U).
$$
Each record is $(n_0,n_1,A,t_0,T,Z,h,a,b,c,e,f,G,\kappa,\eta)$ with all but the first two entries divided by $S=10^8$. Write $\gamma=G/t_0$. We check for $t_0\le t\le T$, $0\le z\le Z$ and $m,\ell\ge0$ that
$$
 m^2q^2\ge h+am+bm\lambda+cm\lambda^2+emp+fmp\lambda
 -\gamma M-16\kappa(z-1)_+^2-\eta m(q^2-1-2p)_+^2. \tag{1}
$$
Here $\kappa,\eta\ge0$ and $9G\ge h$. For $A=0$ use (3) of [Tail.md](Tail.md), and otherwise use
$$
 \mathcal E\le1-3u+(A+1/(4A))\Delta+\sqrt{2(2t+t^2)\Delta}/(4A).
$$
The latter follows as in (3a) there by $-y\cdot y'\le A+f_y f_{y'}/(4A)$.

Average (1) and use $\mathcal E\ge\langle m^2 q^2\rangle$, the moment identities and $\alpha\le C$. Completing the square in $\sqrt\Delta$ as in Section 5 of [Tail.md](Tail.md), a counterexample requires
$$
\begin{aligned}
 0\ge{}& hC+a(1-u)+2bu+c(\chi+2t-4u)+ft\\
 &-\gamma t(9C-3+3u)-16\kappa Ct-\eta t^2-1+3u-\Pi,\\
 \Pi={}&\begin{cases}
 t/[4(\gamma t-1)] & A=0,\\
 (2t+t^2)/[32 A^2(\gamma t-A-1/(4A))] & A>0 .
 \end{cases}
\end{aligned}
$$
Here $\chi=2$ if $c\ge0$, and $4$ otherwise. The coefficient of $\alpha$ before substitution is $h-9\gamma t\le0$. The denominators are positive throughout the interval. Each quotient in $\Pi$ is convex there by polynomial division, leaving a positive multiple of the reciprocal of a positive affine function. The expression on the right is affine in $u$ and concave in $t$ separately. Exact strict positivity at the four corners of $[1/n_1,1/n_0]\times[t_0,T]$ therefore rules out the entire rectangle.

## Certifying (1)

The right side is nonincreasing in $t$, so set $t=t_0$. On each triangle use $w\in[0,1]$ and $s\in\{-1,0,1\}$, replacing $M$ by
$$
 w[m^2p^2+t_0(m-3)^2]+(1-w)s t_0(m-3).
$$
This is a lower bound. Also replace $(q^2-1-2p)_+^2$ by $B_j=2j(q^2-1-2p)-j^2$ for some $j\ge0$. After moving terms to the left the resulting stronger test is $A_m m^2-B_m m+D_m\ge0$, where
$$
\begin{aligned}
 A_m&=q^2+wG(1+p^2/t_0),\\
 B_m&=a+b\lambda+c\lambda^2+ep+fp\lambda+6wG-(1-w)sG-\eta B_j,\\
 D_m&=9wG-3(1-w)sG-h+16\kappa(z-1)_+^2.
\end{aligned}
$$
We have $A_m\ge0$ directly. We verify $D_m\ge0$ and $4A_m D_m\ge(B_m)_+^2$. The test includes the degenerate case $A_m=0$.

In homogeneous coordinates $(x,y,r)$ with $(z,\ell)=(x/r,y/r)$, split at $z=1,2,4,\ldots$ up to $Z$. Each strip is spanned by its two endpoints on $\ell=0$ and the ray $(0,1,0)$. On these triangles use the homogeneous quartic coefficient test in [Tail.md](Tail.md), including midpoint subdivision and taking the positive parts of the polarized coefficients of $B_m$. The checker tries $w$ on the grid of denominator $S$ and $j$ on that of denominator $J=10^6$. Its proposal rule does not affect validity. It checks every sign and range before accepting a triangle. With $t_{\rm int}=S t_0$ it scales $A_m$ by $2SJ^2t_{\rm int}$ and $B_m,D_m$ by $2SJ^2$, so the comparison for the scaled forms is $4AD\ge t_{\rm int}(B_+)^2$.

Run `python3 check_coverage.py` from this directory with assertions enabled. The program uses [check_integer.py](check_integer.py) and [rows.txt](rows.txt), verifies the radius bound on every rectangle, and checks coverage of the full variance interval separately for every integer $n$. All 72 records passed, with 20,357 triangles inspected to maximum depth 10. This verifies the numerical step of the argument. The geometric deductions require separate review.
