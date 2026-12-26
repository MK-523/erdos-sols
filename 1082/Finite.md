# A uniform bound for all orders from four onward

**Theorem.** A set of $n\ge4$ points in the real plane with no three collinear has at least $8n/23$ distinct positive distances.

This is an extension of the affine estimate in **Tail.md**. Its extra ingredients are Altman's convex-polygon theorem, the elementary diameter count, and a refinement of the first proof in [Zhou's explicit bounds note](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex). We use the notation in Sections 1–3 of **Tail.md**. Here $C=8/23$ and a counterexample has $k<Cn$. All checks for this supplement are in **check_finite.py**.

## 1. Restriction to thirteen pairs of integers

Take a counterexample of smallest size. Write $h$ for the number of hull vertices. By [Altman's convex-polygon theorem, as stated and proved in Zhou, §1](https://github.com/Puniru01/erdos-1082-note/blob/main/papers/03_lower/ExplicitBounds.tex), the hull determines at least $\lfloor h/2\rfloor$ distinct distances. Thus $h\le2k+1$. A diameter pair consists of the unique opposite supporting extrema along the direction of its oriented segment. Those extrema vary only across the outward hull edge normals and their negatives, so at most $2h$ ordered diameter pairs occur.

In fact $3k>n$. As in Section 1 of **Tail.md**, $3k\ge n$. If $3k=n$, then $\sum_{x,d}(a_{xd}-3)^2\le3n$ by the witness identity (1). At a hull vertex the diameter degrees average at most two over the hull, so the diameter column contributes at least $h$ there by convexity. Every interior point has diameter degree zero. The other $k-1$ columns in its row sum to $3(k-1)+2$, so the sum of their squared integral deviations from three is at least two. Hence
$$
 3n\ge11(n-h)+h\ge 13n/3-10.
$$
The only possible case is $n=6$, $k=2$ and $h=5$. All five hull vertices lie on a circle about the interior point, with radius the shorter length. Since a circle centered at a hull vertex meets this circle in at most two points, every hull vertex sees precisely two others at that shorter length. These two are the images under rotations by $\pm\pi/3$ about the center. This is impossible because a nonempty finite set of noncentral points closed under that rotation has cardinality divisible by six. This diameter argument follows Ágoston and Bhowmick as presented in Zhou's note.

The affine bound $k>0.35032n-0.326$ suffices for $n\ge131$. Among smaller $n$ the conditions
$$
 n/3<k<8n/23,\qquad 100000k>35032n-32600
$$
leave precisely the pairs $(n,k)$ below.
$$
\begin{gathered}
 (26,9),(29,10),(32,11),(35,12),(38,13),\\
 (49,17),(52,18),(55,19),(58,20),\\
 (72,25),(75,26),(78,27),(95,33).
\end{gathered}
$$

Deleting $j$ points loses at most $Cj$ labels if at least four points survive, by minimality. For two or three survivors at least one length remains, and $k\le Cn-1/23$ implies $k-1\le C(n-3)$. For one survivor use the centered absolute-value argument in Section 1 of **Tail.md**. Thus the bound $\langle(z-1)_+^2\rangle\le Ct$ still holds.

## 2. Column estimates

Let $\alpha=k/n,\ u=1/n,\ \epsilon=3\alpha-1+u$, and set
$$
 g_d=(3-m_d)_+,\quad Z=\max_d g_d,\quad w=U-uZ^2,\quad R=3\epsilon-uZ^2-w-\Delta=H .
$$
The diameter count and integrality give $Z=3-2j/n$ for some integer $1\le j\le2k+1$. Indeed the least frequent length has at most as many realizations as the diameter. Choose one label attaining $Z$. On the other labels Cauchy–Schwarz gives
$$
 G_*=\langle g\rangle\le G=\frac{\epsilon+uZ+\sqrt{(\alpha-u)w}}{2}.
$$
Here $2G_*=\epsilon+\langle |3-m|\rangle$, and $G_*\ge\max(\epsilon,uZ)$. A second application on those labels gives
$$
 \langle gm\rangle=3G_*-\langle g^2\rangle
 \le 3G-uZ^2-\frac{(G-uZ)^2}{\alpha-u}=B.
$$
This substitution is valid when $G-uZ\le3(\alpha-u)/2$, checked for every box that needs it.

Write $b=mp$, $V=\sqrt t/L$, $\beta=\min(C,R/(3-Z)^2)$. Since $z-1\le p$ and $\langle b^2\rangle\le Rt$, the deletion inequality and $m_d\ge3-Z$ yield $\langle(z-1)_+^2\rangle\le\beta t$. With $M=\langle\lambda^2\rangle$, equation (2) and $\lambda^2\le4+16(z-1)_++16(z-1)_+^2$ give
$$
 \begin{aligned}
 3M&\le\langle m\lambda^2\rangle+\langle g\lambda^2\rangle\\
 &\le 2L^2-4u+4G+(2+16Z\beta)t+16\sqrt{\beta Ut}.
 \end{aligned}
$$
As $t\le RM$ by the row identity, $G\ge u$ and $L\ge1$, we obtain
$$
 A V^2\le J V+RQ,\qquad
 A=3-(2+16Z\beta)R,\quad J=16R\sqrt{\beta U},\quad Q=2+4(G-u).
$$

## 3. Retaining the positive projection term

The energy argument proving the lower bound for $t$ in **Tail.md** gives, before discarding the terms in $p^2$,
$$
 \mathcal E\ge\tfrac32L^2-3u-\tfrac32t-B-2\langle gb\rangle+
 \left\langle\frac{3-g}{m}b^2\right\rangle .
$$
The final term dominates $\langle gb\rangle^2/U$, since $(3-g)/m=1$ whenever $g>0$. Also $\langle b\rangle=0$, so centering $g$ under uniform averaging over the $k$ labels gives
$$
 \langle gb\rangle^2\le (U-\epsilon^2/\alpha)Rt.
$$
The upper bound (3) in **Tail.md** can be sharpened to
$$
 \mathcal E\le1-3u+\Delta+\sqrt{(1-2u)t\Delta}.
$$
Indeed the defect vanishes on the diagonal, so the second moment used for $(r_y+r_{y'})/2$ can omit the diagonal, reducing it from $t/2$ to $t/2-ut$.

Compare the bounds, divide by $L^2\ge1$, and write $x=\langle gb\rangle/L^2$. The two terms involving $x$ are bounded above by $2x-x^2/U$. This expression increases up to $x=U$ and then decreases. Consequently a counterexample requires
$$
 \frac12\le\Delta+B+V\sqrt{(1-2u)\Delta}+2b_0-b_0^2/U+\frac32V^2,
 \qquad b_0=\min\{U,V\sqrt{R(U-\epsilon^2/\alpha)}\}.
$$

## 4. Verification

The checker enumerates the integer parameters and uses the box $[0,3\epsilon-uZ^2]^2$ for $(w,\Delta)$ when nonempty. It excludes impossible boxes using $R\ge0$ and $G\ge\max(\epsilon,uZ)$. For each remaining box it uses upper endpoints for $U,G,\Delta$ and lower endpoints of $w,\Delta$ for the upper bound on $R$. These substitutions give a lower bound for $A$ and upper bounds for $J,Q,B$. When the lower bound for $A$ is positive, the positive quadratic root bounds $V$ above. All substitutions in the last display preserve upper bounds because $2b_0-b_0^2/U$ is increasing in $U$ and in the uncapped argument of the minimum. Each square root is rounded upward using the integer square root at scale $10^8$. Otherwise all checks are rational. A box not yet certified is bisected along its longer axis.

The check terminates on 7,612 boxes at depth at most 14, rejecting all thirteen pairs. Run `python3 check_finite.py` with assertions enabled after verifying the affine bound. This certifies the numerical step, with the preceding mathematical reductions and Altman's theorem as inputs.

