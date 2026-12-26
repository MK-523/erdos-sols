# A finite-order bound through 100 points

**Claim.** Under the no-three-collinear condition, $D(P)>7n/20$ for $4\le n\le100$. This supplement uses the affine and uniform estimates in [Tail.md](Tail.md) and [Finite.md](Finite.md). It also uses the previously reported small-order half bound only at $n=20,23$. The additional exact check is **check_100.py**.

Take a smallest counterexample, put $k=D(P)$ and $C=7/20$. By [Finite.md](Finite.md), $8n/23\le k\le7n/20$. For $4\le n\le23$ only $(20,7)$ and $(23,8)$ are possible, both excluded by [Zhou, §4.2 and references](https://aixiv.online/pdf/2612.07813). This last result is an external computer-assisted input. Our checker does not reproduce it. For $24\le n\le100$ only thirteen pairs remain.

Use $\alpha=k/n$, $u=1/n$, $\epsilon=3\alpha-1+u$ and all definitions from the previous two notes. When at least four points survive, deleting $j$ points loses at most $Cj$ labels. This holds also for three survivors if they determine at least two lengths. For the bound $\langle(z-1)_+^2\rangle\le Ct$ we address the exceptions as follows. If at most three points have $r_x\le s$ with $s\ge0$, and exactly three survive, the loss is at most $k-1$. If the remaining three determine only one distance then they form an equilateral triangle. Regardless of its shape, the three survivors have total centered radius less than $-(n-3)s$. Hence at least one has $r_x<-s$. Thus $\#\{x:|r_x|>s\}\ge n-2$ and $k-1\le C(n-2)$ suffices for the absolute-value deletion estimate. With two survivors the same numerical inequality holds directly, and with one use Section 1 of [Tail.md](Tail.md). This proves the required integrated bound.

## 1. Two geometric restrictions

Sort the $r_x$ as $r_1\ge\cdots\ge r_n$. Deleting any two points preserves every distance since $2C<1$. For a label with $v_d=z_d-1>0$, each edge of this length satisfies $r_x+r_y\ge2v_d$ by the triangle inequality. Deleting the two largest radii shows $r_3+r_4\ge2v_d$ and $r_2\ge v_d$. Among the first four points choose a pair not at this length, possible since the plane has no four mutually equidistant points. Delete the other two of the four. A surviving edge of this length has an endpoint outside the first four, so $r_1+r_5\ge2v_d$. Consequently the first five have total centered radius at least $5v_d$. Cauchy–Schwarz on them and on their complement gives
$$
 v_d^2\le (n-5)t/5.
$$
We henceforth write $v_d=(z_d-1)_+$ so the bound holds for all labels.

We also use the following detail of [Altman's proof, reproduced in Zhou's Lemma 1](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex). If $h$ is the number of hull vertices, both boundary arcs of every diameter have at most $k+1$ sides. Indeed the chain argument in that proof produces at least $b-1$ distinct lengths from the longest such arc of $b$ sides. The two arcs at a fixed endpoint therefore restrict the opposite endpoint to cyclic offsets between $h-k-1$ and $k+1$, inclusive. This gives a maximum diameter degree of $2k+3-h$.

## 2. Sharpening the moment bound

Choose a least frequent distance, with $j$ unordered realizations. Put $m=2ju$, $Z=3-m$, $w=U-uZ^2$ and $R=H=3\epsilon-U-\Delta$, as in [Finite.md](Finite.md). We have $1\le j\le2k+1$. Each of the other labels has $g_d=(3-m_d)_+\le Z_2=\min(Z,\sqrt{nw})$. A counterexample has $t>0$, since $t=0$ places all sites on one circle, giving the half bound.

Define
$$
 B=\min\left\{\frac{1-5u}{5},\frac{R}{m^2}\right\}.
$$
If $w<u(3-4\alpha-2u)^2$, the distinguished label must be the diameter. Otherwise the diameter alone would contribute at least this much to $w$, by the diameter count. In this case also take the minimum with $u(2k+3-j-m)/m$. Indeed $h\ge j$ and the degree bound gives $\operatorname{Var}_x(a_{xd})\le m(2k+3-j-m)$ for the diameter. Since $m_dp_d=\mathbb E(a_{xd}-m_d)r_x$, Cauchy–Schwarz gives $uv_d^2/t\le B$ for the distinguished label. The other two terms defining $B$ follow from the five-point estimate and $\langle m_d^2 v_d^2\rangle\le Rt$.

Set $B_2=(R-m^2B)/(3-Z_2)^2$. Then
$$
 \langle v^2\rangle/t\le \beta=\min(C,B+B_2),\qquad
 \langle gv^2\rangle/t\le \theta=\min(CZ,ZB+Z_2 B_2).
$$
To justify substituting an upper bound for the first contribution, let $b=uv_d^2/t$ at the distinguished label. The contribution of all other labels is at most $(R-m^2b)/(3-Z_2)^2$. Both resulting bounds are nondecreasing in $b$ since $m\le3-Z_2$ and $Z\ge Z_2$.

Repeat Section 2 of [Finite.md](Finite.md) with these estimates. For $V=\sqrt t/L$ where $L^2$ is the normalized trace quantity of [Tail.md](Tail.md), this yields
$$
 AV^2\le J V+RQ,\qquad A=3-(2+16\theta)R,\quad J=16R\sqrt{\beta U},\quad Q=2+4(G-u),
$$
where $G=(\epsilon+uZ+\sqrt{(\alpha-u)w})/2$.

## 3. A shifted quadratic estimate

Set $a=2.8$, $\tau=3-a$, $s_d=a-m_d$, $g'_d=(s_d)_+$ and $y_d=m_dp_d/L^2$. We have $\langle y\rangle=0$ and $\langle y^2\rangle\le R V^2$. Apply the conditional variance identity in [Tail.md](Tail.md) with coefficient $a$ instead of three, then use $|q_d|\le1+p_d$ on the positive deficits. This gives
$$
 \mathcal E\ge a(L^2/2-u-t/2)-
 \left\langle g'm+2g'mp-\frac{a-g'}{m}(mp)^2\right\rangle ,
$$
where within brackets $m$ denotes the label-dependent $m_d$. On dividing by $L^2\ge1$ the bracket is at most
$$
 \left\langle g'm+2g'y-\frac{a-g'}{m}y^2\right\rangle .
$$

Take $\lambda=1.1$, $c=0.16$ and $d_0=1/3$. The checker verifies $m_d\le3+\sqrt{3\epsilon/u}\le a/d_0$. Subtract $2cy$ inside the average and complete the square with the extra term $-\lambda y^2$. For positive $s_d$ use $(a-g'_d)/m_d=1$, and otherwise use $a/m_d\ge d_0$. Writing $A_0=a-2c/(\lambda+1)$ and $B_0=\lambda/(\lambda+1)$ gives the upper bound
$$
 \lambda RV^2+\frac{\alpha c^2}{\lambda+d_0}+
 \left\langle A_0(s_d)_+-B_0(s_d)_+^2\right\rangle .
$$

For either $(P,e)=(1.5,0.40829)$ or $(2.2,0.28482)$ the inequality
$$
 A_0x_+-B_0x_+^2\le P(x+e)^2
$$
holds for every real $x$. For $x\ge0$ this follows from $(A_0-2Pe)^2\le4(P+B_0)Pe^2$, checked exactly. For the distinguished label use the exact $s_d=Z-\tau>0$. For all other labels apply the quadratic bound and sum, giving
$$
 T=u[A_0(Z-\tau)-B_0(Z-\tau)^2]
 +\min_{(P,e)} P\{w+2(e-\tau)(\epsilon-uZ)+(e-\tau)^2(\alpha-u)\}.
$$

The sharpened upper energy estimate in Section 3 of [Finite.md](Finite.md) now forces
$$
 \frac12\le \tau(1/2-u)+\Delta+V\sqrt{(1-2u)\Delta}
 +(\lambda R+a/2)V^2+\frac{\alpha c^2}{\lambda+d_0}+T.
$$
In rearranging we used $(1-\tau u)/L^2\le1-\tau u$.

## 4. Verification and scope

The program **check_100.py** enumerates $n,k,j$, subdivides the same $(w,\Delta)$ box as **check_finite.py**, and applies the updated inequality. The upper endpoint of $w$ bounds $Z_2$ and determines whether the diameter condition applies throughout a box. In computing $B,B_2$ it uses the upper bound for $R$, which can only increase the bounds for $\beta,\theta$ since their expressions before maximizing over $b$ increase in $R$. The lower bound for $A$ and upper bounds for $J,R,Q$ then give an upper bound on $V$ whenever $A$ is positive. The rest is monotone in its displayed upper bounds. Square roots are rounded upward at scale $10^7$.

Running `python3 check_100.py` with assertions enabled checks all thirteen pairs in 30,743 boxes to depth at most 14. This numerical check depends on the preceding mathematical arguments and the indicated external inputs.

