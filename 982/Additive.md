# An additive improvement for Erdős 982

This supplement inherits the notation, cases and references of [the 831/2000 note](Uniform4155.md). In particular, P refers to [Doruk Yüksel's original argument](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md).

**Proposed theorem.** For every strictly convex planar polygon with $n\ge3$ vertices, the largest number $K$ of distinct positive distances from one of its vertices satisfies

$$
 K\ \ge\ \left\lceil \frac{831n}{2000}-\frac13\right\rceil .
$$

Here are the changes in full. Take $\delta=1/6$, $\eta=1/2-\delta=1/3$ and $c'=c+\delta\nu$. Assume $K<cn-\eta=c'n-1/2$. The triangle case is immediate. The elementary $2n/5$ bound and rounding now suffice for $4\le n\le24$. We use $\nu\le1/25$ henceforth. The companion checker for this stronger result is [checkAdditive.py](checkAdditive.py).

### Two finite contributions

In P §2.1 the level-two charge at the support itself is discarded. The support has at least $n(1-H)-2K+2\max(nt_1,nt_2)$ such charges, writing $t_1,t_2$ for the near arm fractions there. Their sum of arm lengths is $H-\nu$, so this is at least $n(1-2c')$. To check that the charge is available, let $b_0=n(1-H)$ and let $a_0$ be the number of distinct outside distances from the support. The sum over its classes of $\binom{k}{2}$ is at least $(b_0-a_0)+(b_0-2a_0)_+$, since each class supports both contributions simultaneously. The level-one trapezoids take half of the first contribution for each arm. In [P §2.1](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), the second level uses the noncentral right endpoint and the strict reversal count on each open edge, including the first edge from the support. A strict reversal cannot be a tie at the support. No level-two term at the support is needed, and the changes in (2) still use only those same noncentral endpoints and open edges. Thus the extra term can be included once in each application of (1).

Use P(4) with $c'$ and add this term. Since
$D_{c'}(H)=D(H)-(6-10c-H)\delta\nu+5\delta^2\nu^2$,
we recover (1) with $(1-H)/2$ replaced by

$$
 \gamma(H)=(1-H)/2-(6-10c-H)\delta+1-2c-2\delta/25 .
$$

The $5/4$ upgrade is valid for $|a|\le 1-2c'$. The bounds $H<2c'<.845$, $D(x),D(.845),\gamma(.845)>0$ and concavity of $D$ first give $H<x$. Also $\gamma(x)>c-x/2$ and $\gamma(H)=\gamma(x)+(1/2-\delta)(x-H)$. Hence $F(x-H)>\gamma(H)\nu$ implies $H<x-\nu$ because $(x-H)/4\le (1/2-\delta)(x-H)$ and $\gamma(x)-(c-x/2)>.00217$. These arguments need $H>1/5$ for the two-level estimate, so $n(1-H)<2K$ as required by P §2.1. For $H\le1/5$ the resulting upper bound on $H$ is immediate. After obtaining it, every outside count exceeds $c'n$ since $1-x>c'$ throughout the stated range.

For (3), retain the actual end counts $a_{\rm first}+a_{\rm last}$ in P §3.3 instead of their lower bound 2. The outside targets farther along each contact arm give pairwise distinct distances from the corresponding block endpoint, including when that endpoint is $X$. Write $L_1,L_2,L_3$ for the arc lengths in edges on $XY,XZ,YZ$. Arm $i$ gives $L_i-nt_i$ outside targets, even if the block has no noncentral vertex on this arm. These bounds apply separately to the two end counts, so no disjointness between their distance sets is required. Since $L_1+L_2+L_3=n$ and $L_3\le K$ by strict monotonicity from $Y$, we obtain

$$
 a_{\rm first}+a_{\rm last}\ \ge\ n-K-nP>n(1-x-c)+2+\eta,
$$

using $P=H_X-\nu<x-2\nu$. Thus the extra term in (3) is at least $(1-x-c)\nu+\eta\nu^2$. For an explicit expansion take $S=s+\nu$, $H=S+d$, $b_0=1-H$ and $K_0=c-\eta\nu$. Here $b_0$ and $K_0$ are normalized and $K_0$ is an upper bound for $K/n$. Let $U_0$ denote an upper bound for the sum of the block's outside-distance counts divided by $n^2$. From P(6) we can use

$$
 U_0=SK_0-\tfrac12(S^2+\nu H-\nu S-\nu^2)-G .
$$

The four lower bounds in the argument of [P §3.3](https://github.com/dorukyksl/erdos-982-general-bound/blob/main/PROOF.md), before they are compared with the budget $b_0(b_0-\nu)/2$, are

$$
\begin{array}{ll}
\text{block ties}& 2Sb_0-3U_0,\\
\text{internal edge reversals}&(S-\nu)(b_0+\nu)-2U_0+\nu(1-x-c+(2+\eta)\nu),\\
\text{remaining near rows}&d(b_0-K_0)+(d^2+r^2)/4-d\nu/2,\\
\text{outside rows}&(b_0-K_0)(b_0-K_0-\nu).
\end{array}
$$

The endpoint term in the second line restores one copy of each end count after subtracting twice the total outside count. This is the degree sum for a path, so the estimate is compatible with the use of $U_0$ even when cuts change which protected distances are counted at an end. Adding the four lines and subtracting the budget gives coefficient $9/4+\eta+\delta^2-3\delta>0$ for $\nu^2$. After the cut loss $5d\nu$ used for (4), the new linear coefficient is

$$
 b(s,d)=B+4s-1/2-5d+1-x-c-\delta(2-2c+3s-d).
$$

It is positive if $s\ge.215$ and $d\le x-s$, or if $s\ge.211$ and $d\le.19$, by evaluation at the corresponding corners. Indeed, $b(s,d)$ increases in $s$ and decreases in $d$, with $b(.215,x-.215)=.0021175$ and $b(.211,.19)>.04629$. Only use (4) in this range. The proof of $w<.24241$ is unchanged, as is the use of (4) at $s=u>.2305$ in Case 3. For the smaller block in Case 1, which uses (3) directly, $b(m,0)>5(.24241)/2$ covers the actual linear loss because $b(u,d)+5d\ge b(m,0)$ for $u\ge m$ and $d\ge0$.

### Adjustments to Case 1

In the penalty for arm $i$ take $q_i=q+(1+\delta)\nu-\Delta_S$. By substitution, $k_i-n(v_i-q_i)-1/2>n(x-c)>0$, so $k_i>n(v_i-q_i)+1/2$, $0\le q_i\le q+\delta\nu$, and $q_1+q_2=q+(1+2\delta)\nu+\rho$. The unchanged suffix choice now gives

$$
 F(q+\nu-\rho)>2\gamma(x)\nu+h^2+E
 -\tfrac12(q+\delta\nu)(q+(1+2\delta)\nu+\rho).
$$

Since $q<.24241-m$,

$$
 2\gamma(x)>c-x/2+(1+3\delta/2)q+
 (1/4+\delta(1+2\delta)/2)\nu,\qquad
 c-x/2>(q+\delta\nu)/2.
$$

Indeed, the product in the preceding lower bound contributes at most $q^2/2+(1+3\delta)q\nu/2+\delta(1+2\delta)\nu^2/2+(q+\delta\nu)\rho/2$. The displayed comparisons pay the $\nu$ and $\rho$ terms together with the change from $F(q+\nu-\rho)$ to $F(q)$, recovering (6) unchanged. The interval check uses (7) only for rectangles on which $w\ge .215$ or $\ell\le.19$. On every other rectangle retained after the domain test, the lower bound already gives $V>t^2$ after the same monotone substitution, with $t$ the upper endpoint of the $\ell$ interval. Thus (8) alone excludes them.

### Adjustments to Cases 2 and 3

With $Y$ short, $|b|<.154<1-2c'$ still follows from (1). In the common lower bound for $u$, the second gain argument on $YZ$ now satisfies $J\ge S-\delta\nu$. Since $\delta<1/4$ this fits the previous $\nu/4$ shift and the argument for $u>.2305$ stays valid.

When both ends are short, $H_*>(1-.24241-1/25)/2>.355$. The second gain argument is at least $S-(1+\delta)\nu$, still within the $5\nu/4$ shift. Use the interval $[.355,x]$ with the same tangents. Their loss is smaller than $\gamma(x)\nu$.

In Case 3, at $X$ the second argument of each gain in (2) loses at most $\delta\nu$. The loss in the tangents is at most $4\delta(l+e)\nu<\gamma(x)\nu$, with $l,e$ the two tangent parameters. At $Y$ the two near-arm shifts still fit $\nu/4$. The outside second argument is at least $I_2-(1-\eta)\nu$. The total loss at $Y$ is bounded by

$$
 \nu\big[(x+.12)/8+p+q/2+t+(1-\eta)s\big]<\gamma(x)\nu .
$$

Thus (9)–(11) and their quadratic comparison are unaffected. The companion script checks the additional endpoints and restricts (7) as above. It also reconstructs the two finite expansions as polynomial identities, by equality on three distinct grid values for each variable of degree at most two. The geometric bounds entering those identities remain mathematical arguments to be reviewed.


## Reproduction and scope

Run `python3 -B checkAdditive.py` with Python 3.9 or newer and assertions enabled. The adaptive cover now has 319 terminal rectangles. Three are outside the domain, 104 fail the lower bound test for $L$, 16 fail $V_0\le t^2$, and 196 fail the joint test in the 831/2000 note. The script also checks all 32 quadratic branches.

Compared to $\lceil 1661n/4000-1/2\rceil$, the first increases are at $n=25,30,37,42$. These are comparisons of formulas. They do not establish optimality at any of those orders. The proof is a proposed improvement pending external mathematical review and does not establish the full $\lfloor n/2\rfloor$ conjecture.
