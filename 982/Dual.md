# Two cuts and an extra arm contribution for Erdős 982

**Proposed theorem.** In every strictly convex real planar polygon of order $n\ge3$, a vertex determines at least

$$
\left\lceil\frac{8311}{20000}n-\frac14\right\rceil
$$

distinct positive distances. This gives the coefficient $0.41555$. The target in [Erdős 982](https://www.erdosproblems.com/982) is $\lfloor n/2\rfloor$.

The proof builds on [Yüksel's contact triangle and bisector method](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), called P below. It uses the notation and numbered equations of [Uniform4155.md](Uniform4155.md) (U) and [Quarter.md](Quarter.md) (Q). Read U for the geometric reductions and Q for the finite estimates, including the [endpoint count](Additive.md). This supplement specifies the changes to both arguments. The [exact arithmetic checker](checkDual.py) treats the continuous domains by rational inequalities. The geometry and the combination of estimates are written arguments requiring independent review.

## 1. Parameters and support estimates

Write $K$ for the largest pinned count and suppose $K<cn-1/4$. Take the following rational values.

$$
c=.41555,\quad x=.417382,\quad w_{\max}=.242708,\quad
u_0=.229,\quad \xi=x-c .
$$

Recompute $m=1-2x$, $a_0=c-x/2$, $g=1/2-c$, $A,B,D,F$ in U with these parameters. In all radius-block computations use $3w_{\max}$ for the old $.72723$. The asserted integer bound agrees with Q for $3\le n<145$ by direct comparison. Hence $\nu=1/n\le\epsilon=1/145$.

The starting estimates of Q §§1–3 hold with $G_0=a_0/2$ and one weakening. In (12) and its consequences use

$$
D_*(H)=D(H)-10^{-7}.
$$

Indeed, the support estimate before rounding in Q still gives $H<x$ by the four corner tests for $H>1/5$. For $145\le n<1400$ the least positive residue of $8311n-5000$ modulo $20000$, divided by $20000$, gives the gap $\zeta_n$. The checker verifies $1.30\min(\zeta_n,.05)\ge3/(16n)$. For $n\ge1400$ discard the gap and use $3/(16n^2)<10^{-7}$. Since $D_*(x)>0$, the comparison with $F$ is unchanged and $x-H>\nu/2$. This is immediate when $H\le1/5$. Thus $u>m$, $P<x-1.5\nu$, and the argument in Q §3 gives $w<w_{\max}$. The finite coefficient $b$ there satisfies

$$
b(w_{\max},x-w_{\max})>0,\quad b(m,0)>5w_{\max}/2,\quad
b(u_0,x-u_0)>-.024 .
$$

We continue to use (13) from Q, including the finite contribution from open edges.

## 2. Case 1, the long end at Y

Put $q=u-m$, $e=w-u$, $h=u-w/2$. Replace $R$ from (6) by

$$
R'(u,w)=h^2-a_0q-3q^2/4+\xi q-\xi^2.
$$

There are two improvements to the estimate at $Y,Z$.

First, Q §4 gives $k_i-n(v_i-q_i)-1/2>n\xi$. Use the penalty $(q_i-\xi)_+^2/2$ by the same midpoint sum. Compared with $q_i^2/2$ this saves at least $\xi q_i-\xi^2/2$. Since $q_1+q_2\ge q$, the two savings together are at least $\xi q-\xi^2$.

Second, let $d_Y$ be the fraction near both $X,Y$ on $XY$. Let $b_Y'$ be the signed near-arm imbalance at $Y$, with $YX$ first. All vertices exclusive to $Y$ on that arm lie at distance less than half the altitude from $Y$, by the last paragraph of P §5.2. Use the level-one part of (13) with width equal to the near length of this arm and initial segment equal to its exclusive length. Its argument is

$$
y=(H_Y-\nu+b_Y')/4-d_Y
\ \ge\ (x-q+b_Y')/4-d_Y-3\nu/8
$$

by $\Delta_Y+\Delta_Z+\rho=q+\nu$ and $\Delta_Z>\nu/2$. This is a near-row contribution. The opposite-list contributions in U are at outside observers, so both charges are available. With $N_Y=(x-q)/4-d_Y$ we have

$$
y_+^2+\nu y_+ +3(b_Y')^2/4
\ \ge\ (N_Y+b_Y'/4)_+^2+3(b_Y')^2/4-\nu^2/4
\ \ge\ \frac{12}{13}(N_Y)_+^2-\nu^2/4 .
$$

For the first step use $y_++\nu/2\ge(N_Y+b_Y'/4)_+$, and for the second complete the square.

Applying Q §4 with the extra $\nu^2/4$ loss replaces $.8125$ by $1.0625$ in its first absorption inequality. It still holds at $q=w_{\max}-m$ and $\nu=\epsilon$, as does the second one. The result is

$$
R'(u,w)+E+\frac{12}{13}(N_Y)_+^2\le 0 . \tag{14}
$$

Here $E$ is the suffix gain of U for either labeling. The function $R'$ decreases in $w$ and in $u$ on $m\le u\le w\le w_{\max}$, since $2u>w$ and $4R'_u\le 4m-4c+2x+4\xi<0$. Also $R'(.211,.211)>0$ and $R'(m,w_{\max})>0$. In particular $w>.211$, and (7) holds with the finite correction from Q §4.

## 3. Two cuts on the exclusive block

As in U label the arms so $\ell_1-\ell_2=-z\le0$. Use $a=v_1-v_2$, $b=e_1-e_2$, $e_i=w_i-v_i$ and $V$ from U (8). Both cuts can now be used in (3) with $s=u$ and $f_i=\ell_i$. Put $c_1=a+e_1$, $c_2=-a+e_2$, and

$$
\Phi(k_1,k_2)=k_1c_1+k_2c_2-k_1^2-k_2^2+k_1k_2 .
$$

Let $M$ be the maximum of $\Phi$ over the **entire** nonnegative quadrant. We claim
$$
0\ge V+J,\qquad J=-5az/2+(b-z)^2/4+5M. \tag{15}
$$

In fact the optimizer is $((e+c_1)/3,(2e-c_1)/3)$ for $-e\le c_1\le2e$, $(0,c_2/2)$ below this interval, and $(c_1/2,0)$ above. These follow from the two partial derivatives and strict concavity. The optimizer always has $k_i\le v_i$. In the interior formula $2(e+e_i)\le4e\le2u\le3u\pm a$ since $2(w_{\max}-m)\le m$. In either boundary formula use $e_i\le u$. Its coordinate sum is at most $w/2$, by $e\le u$ in the first formula and $|a|\le u$ otherwise.

Round the maximizer down in each coordinate to a multiple of $\nu$, losing $\delta_i\in[0,\nu)$. Each coordinate with nonzero loss has zero partial derivative. Including the linear penalty $-\nu(k_1+k_2)$ in (3), the loss relative to $M$ is

$$
\nu(k_1+k_2)+\sum_i(\delta_i^2-\nu\delta_i)-\delta_1\delta_2\le\nu w/2
$$

where the $k_i$ on the left are the unrounded maximizers. The term $(b(u,d)+5d)\nu$ from Q §3, with $d=P-u$, covers five times this loss. This proves (15) by the same block expansion as in U.

Set $p=z/2-3e_2/10$ and $s=(e-p)_+/2$. Both $p+s$ and $s$ are nonnegative since $p\ge-.3e$. Use $M\ge\Phi(p+s,s)=pc_1-p^2+(e-p)_+^2/4$. This trial point need not fit within the arm lengths, since we already realized $M$ up to the stated rounding loss. Combining with $3E\ge 3e_2(a/2-e_1/2-e_2/4)$ cancels $a$ and yields

$$
\begin{aligned}
J+3E
&\ge -z^2+2ez+e_1^2/4-7e_1e_2/2-19e_2^2/20
  +5(e-z/2)_+^2/4\\
&= -H_e(z)+\frac{14}{5}(e_1-2e/7)^2,\\
H_e(z)&=(z-e)^2+5e^2/28-5(e-z/2)_+^2/4 .
\end{aligned}
$$

The arm toward $Y$ has $d_Y=e_i+\ell_i$ for one of $i=1,2$. Thus
$$
N_Y\ge N-|e_1-2e/7|,\qquad
N=(x-q)/4-5e/7-(\ell+z)/2 .
$$

The sum of the last square with $(36/13)(N_Y)_+^2$ is at least $(4/3)N_+^2$ by weighted Cauchy, since $5/14+13/36<3/4$. From (14) and (15) we obtain

$$
V+3R'(u,w)+\frac43 N_+^2-H_e(z)\le0. \tag{16}
$$

## 4. Exact exclusion of Case 1

The left side of (16) increases in $u$ and decreases in $w$ for fixed $\ell,z$. To verify this start with the derivatives of $P_0$ in U. The new $\xi$ term adds $3\xi$ to the $u$ derivative. The $N$ term has the desired signs since $5/7>1/4$. The remaining change subtracts $(5/2)(e-z/2)_+$ from the $u$ derivative and adds it to the $w$ derivative. With $d_0=x-.211$ and $0\le z\le\ell\le d_0$ we have
$$
2z+(5/2)(e-z/2)_+\le 2d_0,\qquad
2z-\ell/2+(5/2)(e-z/2)_+\le3d_0/2 .
$$
Indeed both left expressions, using $\ell\ge z$ in the second, are increasing in $z$ and $2e\le d_0$. This gives the same derivative tests as U with $.243$ in place of $.2425$.

On the closed rectangle $[w_0,W]\times[l,t]$ for $(w,\ell)$ perform the domain and $R'$ tests from U. Use the corrected $L_0$ of Q and discard if $L_0>0$. Otherwise $z\le Z$, where $Z$ is the smaller of $t$ and a round-up of $2\sqrt{-L_0}$ to the next millionth. In the checker's integer units $L=16\cdot10^{12} L_0$ and the rounded integer is $\lfloor\sqrt{\lfloor-L/4\rfloor}\rfloor+1$.

Increase $w$ to $W$, then decrease $u$ to the bisection lower bound $u_b$ with $R'(u_b,W)>0$. Put $e_b=W-u_b$. Since $V$ increases in $\ell$ and $H_{e_b}$ is convex in $z$ (its second derivatives off the join are $11/8,2$ and it is continuously differentiable), (16) requires

$$
V(u_b,W,l)+\frac43\left(\frac{x-u_b+m}{4}-\frac57e_b-\frac{t+Z}{2}\right)_+^2
\le\max\{H_{e_b}(0),H_{e_b}(Z)\}.
$$

The checker reaches 967 terminal rectangles. Three violate the domain, 46 give $L_0>0$, and 918 fail this last test.

## 5. Short end at Y

In Q §5 use $D_*$ throughout. With $u_0=.229$ and $p=.035$, the two preliminary minima are $881990717/400000000000$ and $273658151/1200000000000$. Thus $u>u_0$. In Case 2 take $p=.034$, $q=.013$. The loss is at most $.09\nu+3\nu^2/4$ since $.75(2p+4q)=.09$. The same concavity tests at $H_*=.353,x-\nu/2$ and $\nu=0,\epsilon$ exclude this case.

### Case 3

The cut at $X$ gives $C\le .024\nu$ with $7r^2/50$ replacing $13r^2/80$ in (9), since
$$
1-5\left(3/2-\frac{u_0}{x-u_0}\right)^2>.56 .
$$

Keep another term from the level-two integral in U (2). When $V>0$, put $I=J-V$. Then
$$
(I+V)_+^2+(I-V)_+^2-2I_+^2
\ \ge\ \min(V,J)_+^2+\min(V,I)_+^2.
$$
This follows by splitting at $I=0,V$. In the middle range the difference of the two sides is $2I(V-I)$. For $V\le0$ the claimed additional gain vanishes. Hence we may add $2\min(V,I)_+^2$ to (13), since the edge surplus in Q is separate from this integral.

On the $XY$ arm in (10), use $V\ge V_1$ and
$$
I=(1-H_X)/2-K/n+t_1-w_1/2
\ge g+a/2-w_1/2-\nu/4
\ge V_2-V_1-\nu/4
$$
by $w_1\le v_1+w_{\max}-u$. Add the term $2T(\min(V_1,V_2-V_1),.01)$ to $X_0$ in (10). The loss is at most $.01\nu$. In Q §5 we can therefore use
$$
X_g=a_0+G_0-.061-.045-.01,\qquad
G_0+.30X_g>Y_l+.024/5,
$$
where $Y_l$ is computed exactly as there with the new parameters. In particular the modified $C+\lambda X_0+\mu Y_0$ is negative.

The additional minimum doubles the number of branches from 32 to 64. Use the same five lists in U, independent of this new choice. The only change to the homogeneous quadratic for fixed $u$ is the coefficient of $r^2$, so the corresponding subtraction in the minimum uses $25/14$ in place of $20/13$. The checker verifies the homogeneous quadratic, the midpoint concavity test and both endpoint minima for every branch. All minima exceed $1/2000$, a contradiction. This proves the proposed bound.

## Verification scope

Run `python3 -B checkDual.py` with assertions enabled and Python 3.9 or later. This checks the new arithmetic. The proof for orders below 145 also uses Q. The [Lean proof](Arm.lean) of the discrete gain in (13) is independent of $c$. The extra integral term here uses the written argument in U and Q. The general theorem has not been verified end to end in Lean.
