# The case of 54 points

**Proposed computer-assisted result.** Every set of 54 points in the Euclidean plane with no three collinear determines at least 20 positive distances.

We use the construction of [Order37.md](Order37.md), with a change to the energy estimate. We show that the contribution from missing witnesses is nonpositive throughout each variance interval. This removes the penalty from the averaged inequality.

## 1. A hypothetical configuration

Suppose the conclusion fails. By [Through100.md](Through100.md), $D(P)>7n/20$ through order 100, so $n=54$ and $k=D(P)=19$. Use $C=19/54$ and the notation of [Coupled.md](Coupled.md), with $u=1/54$ and $\alpha=C$.

For $4\le m<54$ except $m=37$ we have $\lfloor 7m/20\rfloor=\lfloor19m/54\rfloor$. The remaining case uses [Order37.md](Order37.md), giving at least $14>19\cdot37/54$ distances. Thus every subset of order $m$ in this range has strictly more than $Cm$ distances. Deleting $j$ vertices loses at most $\lfloor Cj\rfloor$ labels whenever at least four vertices survive. In particular, any two vertices can be removed without losing a label.

As in Section 1 of [Order37.md](Order37.md), at least two positive labels satisfy $d^2\le4$. Indeed, $\mathbb E|x-y|^2=2$ and the diagonal together with any one positive label has mass at most $(1+\sqrt{159})/54<1/2$, since $m_d^2\le54[a^2]\le159$. Removing the points with $f_x>b$ now gives

$$
 \frac1{54}\#\{d:d^2>4b\}
 \le C\,\mathbb P(f_x>b)+\frac C{54}\mathbf1_{b<1}.
$$

For $b\ge1$ and at most three survivors, at most $17=\lfloor51C\rfloor$ labels exceed $4b$ in squared length. For $b<1$ and two or three survivors use at least one remaining label. With at most one survivor $k=19$ suffices.

Writing $j(s)=\#\{x:r_x>s\}$, the integral estimate of [Order37.md](Order37.md) becomes

$$
 54t\ge \int_0^\infty 2s\,\frac{54j(s)}{54-j(s)}\,ds .
$$

For $1\le j<54$ the maximum of $\lfloor 19j/54\rfloor(54-j)/(54j)$ is $17/54$ at $j=3$. Using the integer estimate at $b=1+s$ and integrating gives

$$
 \langle(\lambda-2)_+^2\rangle\le16\cdot\frac{17}{54}t. \tag{1}
$$

By Altman's convex polygon bound there are at most $2k+1=39$ hull vertices. The diameter argument in Section 1 of [Order37.md](Order37.md) gives

$$
 m_{D_\ast}\le78/54,\qquad \mathbb P_x(a_{x,D_\ast}=0)\ge15/54 . \tag{2}
$$

Consequently $H=[(a-m)^2]\le12/54-(3-78/54)^2/54<0.18$ by the witness identity. The symmetric cap of Section 2 of [Coupled.md](Coupled.md) yields

$$
 (t-9/5)_+^2\le H\left(8C(1+(9/16)^4)(1+t)^2+\frac{16C}{54}(1+t)\right).
$$

If $t\ge11$, division by $(1+t)^2$ gives a left side above $0.58$ and a right side below $0.56$. We therefore have $0\le t<11$. The spatial bounds as in [Order37.md](Order37.md), using the first estimate of [Radius.md](Radius.md), are

$$
 X^2\le1+\sqrt{53t},\qquad 3+t\le D_\ast^2\le4+4\sqrt{48t/6}. \tag{3}
$$

## 2. The sign of the missing-witness contribution

For any distinct targets $v,v'$ put $z'=r_v+r_{v'}$. We have

$$
 -2\le z'\le\sqrt{104t}
$$

since $54t\ge (z')^2/2+(z')^2/52$ by Cauchy–Schwarz on the pair and its complement. When $w>0$, the kernel in Section 3 of [Coupled.md](Coupled.md) satisfies

$$
\begin{aligned}
 G+v\cdot v'+w r_vr_{v'}+j z'
 &\ge G-w+(j-w)z'+w f_vf_{v'}-\sqrt{f_vf_{v'}}\\
 &\ge G-w-\frac1{4w}+(j-w)z'.
\end{aligned}
$$

For every record the verifier requires this last affine expression to be nonnegative at $-2$ and $\sqrt{104T}$, where $T$ is the upper variance endpoint. It follows that the missing-pair contribution in the energy is nonpositive, because it is the negative of the average of the kernel times $c_{vv'}\ge0$ and $c_{vv}=0$. We can use (5) in [Coupled.md](Coupled.md) with $\Pi=0$.

## 3. Averaging and verification

Use precisely the local test (4) of [Order37.md](Order37.md), including the alternative angular estimate in its Section 3, with the final two lines on the right changed to

$$
\begin{aligned}
 &\quad+H_0(X)(a-53/19)+H_1(X)(a\lambda-(54r+2)/19)+H_2(X)(ay+r/19)\\
 &\quad+\mathbf1_{d=D_\ast}\big(h_D+p_D(78/54-a)+q_D(\mathbf1_{a=0}-15/54)\big).
\end{aligned}
$$

Indeed the row sums of $a,a\lambda,R$ are $53,54r+2,-r$. The last line contributes at least $h_D/54$ by (2). Applying (1), the sign result of Section 2 and the remaining identities as in [Order37.md](Order37.md), the necessary inequality multiplied by 54 becomes

$$
\begin{aligned}
 0\ge {}&19h-12G+h_D+53b_0+2b_3+104b_5-51\\
 &+t(53b_2+54b_4+108b_5-B-2s-51w-53\sigma)\\
 &-54\tau t^2-272\kappa t. \tag{4}
\end{aligned}
$$

We verify strict positivity at both variance endpoints. This suffices by concavity, while $U\le0$ allows the local polynomial to be checked at $T$.

The data [order54.txt](order54.txt) and the verifier [check_54.cjs](check_54.cjs) are part of this proposed proof. Run `node check_54.cjs` with a Node.js version supporting BigInt. The record format, interpolation, domain checks and Bernstein tests are those of Section 4 of [Order37.md](Order37.md), with the constants changed as above. The common scale for the local polynomial is $1024\cdot19\cdot54\cdot K_d K_X S^2$ where $S=10^8$. For the kernel check define $Q=4w(G-w)-1$ and $Z=4w(w-j)$. The checker tests $Q+2Z\ge0$ and, if $Z>0$, also $Q\ge0$ and $Q^2\ge104TZ^2$.

The full arithmetic was run in V8 with the same record text supplied in memory. It covered $[0,11]$ using 11 records and inspected 85,343 boxes to depth 30. The minimum right side of (4) over the record endpoints, divided by 54, multiplied by $10^8$ and rounded down, was 260,246. Thus the local bounds contradict (4), proving the proposed result subject to review.
