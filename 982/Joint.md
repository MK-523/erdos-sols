# A uniform bound of 1039/2500 for pinned distances

**Proposed theorem.** For a strictly convex planar polygon $P$ with $n\ge3$ vertices, let $K$ be the largest number of distinct positive distances measured from a single vertex to all the others. Then
$$
 \boxed{K\ge\left\lceil\frac{1039}{2500}n-\frac14\right\rceil.}
$$

This is partial progress on [Erdős problem 982](https://www.erdosproblems.com/982). The coefficient here is $.4156$. The target is $\lfloor n/2\rfloor$.

The geometric inputs come from [Yüksel's bisector proof](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md) and the linked notes in this directory. The sequence of ingredients is [the contact and block estimates](Uniform4155.md) (U), [endpoint accounting](Additive.md), [finite contributions](Quarter.md) (Q), [two cuts](Dual.md) and [the optimum suffixes](Eight.md). This note uses their notation and specifies the changes. Its main addition is a second rectangle test. We keep the exact dependence of both quadratic optimizations on the same two imbalance variables. An indefinite quadratic on one part of the domain forces its minimum to a boundary. This makes the remaining tests univariate.

## 1. Adjusting the support estimate

Suppose $K<cn-1/4$ and use
$$
 c=.4156,\quad x=.417727,\quad w_{\max}=.243014,\quad u_0=.229,\quad
 m=1-2x,\quad a_0=c-x/2,\quad \xi=x-c.
$$

Recompute the functions and constants of Eight with these values, including $D_*(H)=D(H)-10^{-7}$. The rounded assertion agrees with Eight for $3\le n<234$. Use $\nu=1/n\le\epsilon=1/234$ henceforth.

For $234\le n<1400$ take $\zeta_n$ to be the least positive residue of $1039n-625$ modulo $2500$, divided by $2500$. The exact check gives
$$
 1.30\min(\zeta_n,.05)-3/(16n)\ge -\delta_n,\qquad
 \delta_{234}=.000282,\quad\delta_n=0\ (n\ne234).
$$
For $n\ge1400$ use $3\nu^2/16<10^{-7}$ as in Eight. Thus Q (12) holds with $D_*$ and $G_0=a_0/2-\delta_n$. In particular $\Delta=x-H>\nu/2$. Indeed for $H>1/5$ we first have $H<x$ by the corner test. Then
$$
 F(\Delta)-\nu\Delta/4 \ge D_*(x)+\nu G_0 .
$$
The left side increases for $\Delta\ge0$. At $\Delta=\nu/2$ the right side exceeds it by $D_*(x)+\nu^2/16-\nu\delta_n$, strictly positive even at $234$. The smaller near fractions already have the claimed gap.

All later finite comparisons can therefore use $G_0=a_0/2-.000282$ as a common lower bound. In the block computation use $b(u_0,x-u_0)>-.025$. In the derivative tests use $.244$ as a convenient upper bound on $w_{\max}$. The arithmetic checks give the same starting estimates as Eight, including $w>.211$ in Case 1. There we again have $2e\le u$, where $e=w-u$.

## 2. A second test for the long case

Keep the weight-eight test from Eight, including its derivative correction. On any rectangle left over we now also use (15) in Dual and (17) in Eight before the relaxation of their squares. For brevity set
$$
 \theta=17/2,\quad \tau=12\theta/13,\quad y=a+e_1,\quad s=e_2,\quad r=y-2e .
$$
Thus $e_1=e-s$, $a=r+e+s$, $b=e-2s$ and $d=a-b=r+3s$. These local variables $r,s$ are used only for the new test.

Write $M(y)$ for the exact maximum of $\Phi$ in Dual. The gain $E_*$ is as in Eight. The necessary inequality is
$$
 V+\theta R'-\tfrac52az+5M(y)+(b-z)^2/4+\theta E_*+\tau(N_Y)_+^2\le0 . \tag{19}
$$

We can restrict to $y\ge-e$ when proving strict positivity of this expression. For $y<-e$, $M=(e-y)^2/4$ decreases with $y$, while $d<-3e_1$ gives derivative $-e_1/2$ for $E_*$. The $a$ term has derivative $-5z/2$, and $N_Y$ depends on the shared lengths, independently of $y$. Hence replacing $y$ by $-e$ only lowers the expression. No realizability of the changed parameters is needed for testing positivity.

For $y\ge-e$, the exact formulae are
$$
 M=\frac{(r+2e)^2}{4}+\frac{(-r)_+^2}{12},\qquad
 E_*=\frac{rs}{2}+\frac{3s^2}{4}+\frac{(-r)_+^2}{12}.
$$
Indeed $d-3e_2=r$ and $-d-3e_1=-r-3e\le0$. For $M$ substitute the optimizers of Dual §3. In what follows we may relax $s$ to any real number and treat these polynomials on the two half-lines of $r$.

### Reducing to a box

Use a rectangle $[w_0,W]\times[l,t]$ in $(w,\ell)$, the upper bound $Z$ on $z$ and the lower bisection value $u_b$ as in Eight. We also use $V\le z^2$ from U (8). This follows directly by evaluating $\Phi$ at $(z/2,0)$ in the quadrant to get $J\ge-z^2+(3e_1+e)z/2+b^2/4$.

As $V$ increases in $\ell$ and decreases in $w$, we have $V(u,W,l)\le Z^2$. Its derivative in $u$ is $B-c+3u-5(W-u)/2$, positive and increasing. A tangent at $u_b$ therefore gives
$$
 u\le u_b+\frac{Z^2-V(u_b,W,l)}{B-c+3u_b-5(W-u_b)/2}.
$$
Use $u_t$ equal to the smaller of $W$ and this bound rounded **up** to a millionth. Discard an empty interval.

For the two possible arms toward $Y$, replace $N_Y$ by its lower bound with $\ell=t$. These bounds are
$$
 g_1+s,\quad g_1=(x-u+m)/4-e-(t-z)/2,\qquad
 g_2-s,\quad g_2=(x-u+m)/4-(t+z)/2.
$$
Choose $p$ from $\{0,.005,.010\}$ separately for each arm and rectangle, and use $(N_Y)_+^2\ge2p(g_i\pm s)-p^2$. In $V$ use $\ell=l$.

The resulting polynomial at fixed $u,z,r,s$ is quadratic in $w$ with leading coefficient $5+\theta/4$. Its value on $[w_0,W]$ is bounded below by the smaller endpoint value minus
$$
 \mathcal C=(5+\theta/4)(W-w_0)^2/4 .
$$
This follows by subtracting the quadratic from its linear interpolant. It suffices to prove both endpoint values exceed $\mathcal C$ for all $u\in[u_b,u_t]$ and $0\le z\le Z$. The polynomial extension to the endpoints need not respect $w\ge u$ or the earlier bounds on $r,s$.

### Eliminating the remaining variables

At each endpoint $w$ put $e=w-u$, $T=1+3\theta/4$ and use the upper sign for arm one in
$$
 b_s=-e-\tfrac32 z\pm2\tau p,\qquad b_r=5e-\tfrac52z-\frac{\theta b_s}{4T}.
$$
The terms containing $s$ are $Ts^2+(b_s+\theta r/2)s$. After minimizing them over $s$, the lower bound is
$$
 f(u,z)+b_r r+P_{\pm}r^2,
$$
where the subscript of $P$ refers to the sign of $r$, independently of the arm. In detail
$$
\begin{aligned}
 f(u,z)&= V(u,w,l)+\theta R'(u,w)-\tfrac52ez+5e^2+(e-z)^2/4\\
 &\qquad+\tau(2pg_i-p^2)-b_s^2/(4T),\\
 P_+&=5/4-\theta^2/(16T),\qquad P_-=P_++(\theta+5)/12 .
\end{aligned}
$$

The coefficients of $u^2,z^2,ur,zr$ respectively are
$$
 U=8+\theta/4-1/(4T),\quad Z_2=1/4-9/(16T),\quad
 j_u=-5-\theta/(4T),\quad j_z=-5/2+3\theta/(8T).
$$
They satisfy
$$
P_->P_+>0,\quad 4UP_+<j_u^2<4UP_-,\quad 4Z_2P_-<j_z^2.
$$

* For $r\le0$, minimize over unrestricted $r$ with coefficient $P_-$. The result $f-b_r^2/(4P_-)$ is concave in $z$ at fixed $u$. It suffices to use $z=0,Z$. At each such endpoint the result is a convex quadratic in $u$, minimized at the stationary point clipped to $[u_b,u_t]$.
* For $r\ge0$, a minimum exists by compactness in $u,z$ and the positive coefficient $P_+$. The case $r=0$ was already covered in the previous test. At a minimum with $r>0$, an interior value of $u$ is impossible, since the quadratic in $(u,r)$ has a negative direction by $4UP_+<j_u^2$. The same applies to $(z,r)$ since $4Z_2P_+<j_z^2$. Hence only the four corners in $u,z$ remain. At each use $f-\min(0,b_r)^2/(4P_+)$.

The checker scales lengths by $10^6$ and the quadratic values by $10^{12}$. It computes the stationary point using the central difference of a quadratic and checks the leading coefficient by its second difference. The same tangent parameter is used for every corner in each arm test.

## 3. The two short cases

Write $H_0=1-x-w_{\max}$. The common lower bound on $G_0$ costs at most $\delta\nu$, where $\delta=.000282$, in the argument of Q §5. More precisely $H>H_0-\nu/2$ gives
$$
 D_*(H)+\nu[G_0+(x-H)/4]
 >D_*(H_0)+\nu^2/16-\delta\nu
 \ge D_*(H_0)-4\delta^2 .
$$
The identity here uses $D_*(H+\nu/2)$ and monotonicity up to $x$. The two margins $D_*(H_0)+3(1-2c)^2/4$ and $D_*(H_0)+5(.12)^2/4$ both exceed $4\delta^2$. Thus the imbalance upgrade and $|b|<.12$ remain valid.

Use §3 of Eight with the updated constants. The preliminary exclusion uses $.035$ as before. In Case 2 the denominator remains $5$, since $D_*(.353)+3(1-2c-\epsilon/2)^2/4>0$. For Case 3 keep the additional tangent of Dual, with parameter $.01$, and the coefficient $7/50$ on $r^2$ in the block. In the finite comparison use
$$
 X_g=a_0+G_0-.061-.045-.01,\qquad
 G_0+.30X_g>Y_l+.025/5 ,
$$
where $Y_l$ is defined in Q §5. With $\lambda/\mu\ge.30$ and $\mu>5$ this makes the combination strictly negative.

The following rows give $(\lambda,\mu,p,q,t,s,k,l,d,e)$ after division by $10000$. Use the first applicable row. The last two rows distinguish the two choices of the extra minimum in Dual.

* $V_*=V_2$ gives $(25904,64307,378,217,155,170,408,602,503,344)$.
* $I_*=I_2$ gives $(21800,58764,304,188,113,366,525,525,372,234)$.
* $D_*=D_1$ for the arm minimum of U gives $(33364,91629,402,175,135,441,508,507,448,447)$.
* $Q_*=Q_1$ gives $(26284,62300,409,139,143,471,504,507,466,339)$.
* $\min(V_1,V_2-V_1)=V_1$ gives $(27300,71412,379,143,120,461,513,446,463,323)$.
* Otherwise use $(27300,71412,379,143,124,424,513,514,463,323)$.

Ties can be resolved either way as the checker covers all 64 assignments. The same minimum and concavity calculation as in Eight gives a lower bound greater than $3/20000$ for every branch. This is the final contradiction.

## Reproduction and scope

The [exact checker](checkJoint.py) is written in standard Python. Run `python3 -B checkJoint.py` with assertions enabled. The long-case cover has 874 terminal rectangles. Seven violate the domain, 20 have positive corrected $L_0$, 109 fail the test in Eight and the remaining 738 fail the new quadratic test.

The entire proof uses the earlier results for smaller orders. The [directory index](README.md) gives the proof chain and replay commands. Exact arithmetic verifies the stated numerical exclusions. Geometry, the derivation of the inequalities, and the reductions in this note are written proofs requiring independent review. The Lean modules cover selected ingredients. The full general theorem has not been formally verified.
