# A weighted two-arm estimate for Erdős 982

**Proposed theorem.** Let $P$ be the vertices of any strictly convex real planar polygon of size $n\ge3$. Some vertex of $P$ determines at least

$$
\boxed{\left\lceil\frac{20779}{50000}n-\frac14\right\rceil}
$$

distinct positive distances. The coefficient is $0.41558$. The sharp target $\lfloor n/2\rfloor$ remains open in this work.

This supplement to [Dual.md](Dual.md) uses its notation and proof except where specified below. The earlier steps are the [base argument](Uniform4155.md) (U), [endpoint accounting](Additive.md) and [quarter-offset argument](Quarter.md) (Q), all building on [Doruk Yüksel's method](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md). The improvement uses the optimum of a concave quadratic for the two suffix lengths. A larger weight on the two outside lists is then possible, at the cost of a derivative correction in the rectangle test.

## 1. Parameters

Use $c=.41558$, $x=.417589$, $w_{\max}=.242891$, $u_0=.229$, $\xi=x-c$, $D_*=D-10^{-7}$. Recompute the other parameters as in Dual §1. All decimals are rational.

The integer conclusion agrees with Dual for $3\le n<299$. For $n\ge299$ set $\epsilon=1/299$, $G_0=(c-x/2)/2$ and $\nu=1/n$. In the gap calculation for $299\le n<1400$ use the positive residue of $20779n-12500$ modulo $50000$, divided by $50000$. For $n\ge1400$ use the same $10^{-7}$ deduction as in Dual. The remaining support and block estimates hold as there, including the lower bound $-.024$ on the finite coefficient at $(u_0,x-u_0)$. The checker verifies these statements and the absorption inequalities of Dual §2.

## 2. The long end at Y

Keep $R'=R+\xi q-\xi^2$, $h=u-w/2$, $a=v_1-v_2$, $e_i=w_i-v_i$, $e=e_1+e_2$ and $b=e_1-e_2$ from Dual. Set $d=a-b$. We can use (14) with the exact suffix gain

$$
E_*=\frac{d^2-(d-3e_2)_+^2-(-d-3e_1)_+^2}{12}.
$$

Indeed, apart from the linear finite terms, the function to maximize for $0\le s_i\le v_i$ is
$$
s_1(v_1-e_1-s_1)+s_2(v_2-e_2-s_2)+s_1s_2 .
$$
Its unconstrained optimizer is $(h+d/6,h-d/6)$, of value $h^2+d^2/12$. Both lengths are nonnegative since $|d|\le u+e\le3(u-e)=6h$ by $2e\le u$. The upper constraints hold exactly when $-3e_1\le d\le3e_2$. If $d>3e_2$ take $s_2=v_2$, $s_1=(u-e_1)/2$ instead. The first partial derivative vanishes, the second is nonnegative and the value is $h^2+e_2 d/2-3e_2^2/4$. For $d<-3e_1$ interchange indices. This gives $h^2+E_*$ in all cases.

As in Q §4, round the two lengths independently to adjacent integer counts with the prescribed mean. The unconstrained lengths sum to $2h$. In either boundary case one length is already integral in count units and the other is at least $h$. Hence the same additional $h\nu-\nu^2/4$ is retained. In particular,
$$
R'(u,w)+E_*+\frac{12}{13}(N_Y)_+^2\le0. \tag{17}
$$

The function $E_*$ of $d$ is convex, with linear continuations of the quadratic at both ends. Its tangent at $9e_2/8$ gives
$$
8E_*\ge\frac32 e_2(a-b)-\frac{27}{32}e_2^2.
$$

### Combining the two inequalities

Use the same feasible maximum $M$ and $J$ as in (15) of Dual, with the same trial point $p=z/2-3e_2/10$, $s=(e-p)_+/2$ in $\Phi(p+s,s)$. In particular,
$$
M\ge p(a+e_1)-p^2+(2e-z)_+^2/16.
$$

Put $\eta=320/673$ and $\sigma=805/2692$. The displayed tangent cancels $a$ exactly and gives
$$
\begin{aligned}
J+8E_* &\ge -z^2+2ez+e^2/4-4ee_2+\frac{673}{160}e_2^2+\frac5{16}(2e-z)_+^2\\
&=-(z-e)^2+\sigma e^2+\frac{673}{160}(e_2-\eta e)^2+\frac5{16}(2e-z)_+^2 .
\end{aligned}
$$

Recall $\ell_1=(\ell-z)/2$, $\ell_2=(\ell+z)/2$. The shared fraction $d_Y$ equals $e_i+\ell_i$ on the arm toward $Y$. Therefore
$$
N_Y\ge N-|e_2-\eta e|,\quad
N=\frac{x-u+m}{4}-\frac{\ell}{2}
-\max\{\eta e+z/2,(1-\eta)e-z/2\}.
$$
Since $160/673+13/96<3/8$, the square with coefficient $673/160$ and the term $(96/13)(N_Y)_+^2$ together give at least $(8/3)N_+^2$. Adding (15) of Dual and eight times (17) proves
$$
P+\frac83N_+^2\le0,\quad
P=V+8R'-(z-e)^2+\sigma e^2+\frac5{16}(2e-z)_+^2. \tag{18}
$$
Here $P$ denotes this polynomial expression locally. We reserve the earlier meaning of $P$ for the short cases.

### Rectangle test with a derivative correction

Use the same rectangles $[w_0,W]\times[l,t]$, lower bisection point $u_b$ and upper bound $Z$ on $z$ as in Dual §4. First lower-bound $N$ at $u_b,W,t$ for fixed $z$. Indeed each of $\eta,1-\eta$ exceeds $1/4$, so $N$ increases in $u$ and decreases in $w,\ell$.

In $P$ increase $w$ to $W$. Its partial derivative in $w$ at fixed $u,\ell,z$ is
$$
 c-3u-\ell/2-8h-(5/2-2\sigma)e+2z+\tfrac54(2e-z)_+.
$$
Put $T=c-3m-8(m-w_{\max}/2)$. For $z\ge2e$ this derivative is at most $T+3(x-.211)/2<0$, since $z\le\ell\le x-.211$. For $z\le2e$ it is at most $T+(1/2+2\sigma)(w_{\max}-m)<0$, again using $z\le\ell$. Next reduce $\ell$ to $l$, which decreases $V$ and leaves the other terms of $P$ unchanged. We use the constraint $z\le\ell$ before reducing $\ell$.

The $u$ derivative of $P$ is continuous and its second derivative away from the join satisfies
$$
 P_{uu}\ge 15/2+2\sigma>8 .
$$
Consequently, at fixed $W,l,z$ and $u\ge u_b$, we have
$$
P(u)\ge P(u_b)+D_b(z)(u-u_b)+4(u-u_b)^2\ge P(u_b)-\min(0,D_b(z))^2/16
$$
where $D_b$ is the $u$ derivative at $u_b$. With $e_b=W-u_b$ the formula is
$$
D_b(z)= B-c+3u_b+8(u_b-e_b-a_0-3(u_b-m)/2+\xi)
 -(1/2+2\sigma)e_b-2z-\tfrac54(2e_b-z)_+ .
$$

Discard the positive $8R'(u_b,W)$ at the bisection point. Write $N_b(z)=N(u_b,W,t,z)$, in the order $u,w,\ell,z$. Then (18) requires $V(u_b,W,l)\le H(z)$, with
$$
H(z)=(z-e_b)^2-\sigma e_b^2-\tfrac5{16}(2e_b-z)_+^2
-\tfrac83 N_b(z)_+^2+\min(0,D_b(z))^2/16 .
$$

This $H$ is convex. The derivative correction is convex, since it is the square of the nonnegative convex function $(-D_b)_+$ times $1/16$. For the other terms, the two choices in the maximum defining $N_b$ give a maximum of two expressions in $H$. Each expression is continuously differentiable with piecewise quadratic coefficient at least $1-5/16-(8/3)/4=1/48$. Thus it suffices to check $V(u_b,W,l)>\max(H(0),H(Z))$ to discard a rectangle.

The checker uses 559 terminal rectangles. Six violate the domain, 23 have a positive corrected $L_0$ and 530 fail the last necessary comparison.

## 3. Short end at Y

Use the preliminary exclusion from Dual §5 with $u_0=.229$ and $p=.035$. Each of the two quadratic minima is positive.

In Case 2 use $p=.034,q=.013$ as in Dual. The support with larger near fraction has $H_*>.353$ and $H_*<x$. Its imbalance $b_*$ has $|b_*|<1-2c-\nu/2$, since
$$
D_*(.353)+3(1-2c-\epsilon/2)^2/4>0
$$
and $D_*$ increases on the interval. Otherwise (12) would be impossible. Thus the imbalance coefficient is $5/4$ and minimizing replaces the denominator $3$ by $5$ in the two endpoint tests of Q §5. The finite loss stays $.09\nu+3\nu^2/4$. The four combinations of the endpoints in $H_*,\nu$ give positive bounds for either branch.

In Case 3 use the extra integral term from Dual §5. Modify the five parameter lists in U by replacing the first entry in the second list by $21800$ and the first entry in the fifth list by $27300$ before dividing by $10000$. These changes preserve $0<\lambda<4$, $\lambda/\mu\ge.30$ and $\mu>5$. The finite comparison in Dual still holds. For each of the 64 choices, the arithmetic checker verifies the quadratic part and the concavity of the minimized quadratic in $u$, and both endpoint minima are greater than $3/20000$. This contradicts the negative weighted combination, as in Dual. This completes the proposed proof.

## Reproduction

Run `python3 -B checkEight.py` with Python 3.9 or newer and assertions enabled. The [checker](checkEight.py) uses integers and exact fractions. The earlier bounds and their checks are used for the small orders. The analytic steps, including the reduction from geometry, are written arguments. The available Lean modules verify selected components only. There is no claim of external review or priority.
