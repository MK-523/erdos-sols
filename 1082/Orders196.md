# Excluding orders 71 through 196

**Proposed finite reduction.** Let $D(P)$ count distinct positive distances determined by a set of $n$ points in the Euclidean plane with no three collinear, and put $C=6/17$. For either of the following bounds in [Erdős problem 1082(i)](https://www.erdosproblems.com/1082), a least counterexample among orders $n\ge4$ cannot have $71\le n\le196$.

* $D(P)>cn$ for any fixed $141/400\le c<6/17$, in particular $c=0.3525$.
* $D(P)\ge6n/17$.

This is a reduction. To conclude a uniform bound one must also exclude least counterexamples outside the indicated range.

The new step is a choice of tangent for the missing-witness estimate, allowing a smaller penalty. We combine it with the diameter estimate on angular spread from [Order37.md](Order37.md). Separate records may handle small and large diameters over the same variance interval.

## 1. Reduction and domains

Take such a least counterexample in the indicated range and use the notation of [Coupled.md](Coupled.md), so $u=1/n$, $k=D(P)$ and $\alpha=k/n<C$. Define $K_j=\lfloor(6j-1)/17\rfloor$ for $j\ge1$ and $K_0=0$. Thus $k\le K_n$. Deleting $j\ge1$ points loses fewer than $Cj$ labels if at least four points survive. In the first case the loss is less than $cj$, and in the second case use $k<Cn$ and the lower bound $C(n-j)$ for the surviving set. Consequently the loss is at most $K_j$. In particular, any two deletions preserve every label.

As in Section 1 of [Order37.md](Order37.md), at least two positive labels have $d^2\le4$. Indeed, $\mathbb E|x-y|^2=2$ while the diagonal and any one positive label have mass at most $(1+\sqrt{3(n-1)})/n<1/2$ by the witness count. If we delete all points with $f_x>b$, labels with $d^2>4b$ must vanish. For $b\ge1$ when at most three points survive there are at most $k-2<C(n-3)$ labels exceeding the threshold. For $0\le b<1$ with two or three survivors at least one label remains, and the possible error with one survivor is at most $C$. Thus

$$
 n^{-1}\#\{d:d^2>4b\}\le C\,\mathbb P(f_x>b)+Cu\mathbf1_{b<1}.
$$

For $b=1+s$ and $s\ge0$ the count is at most $K_{j(s)}$, where $j(s)=\#\{x:r_x>s\}$. Balancing the sum of positive and negative parts and applying Cauchy–Schwarz to the negative ones as in [Order37.md](Order37.md) gives

$$
 nt\ge\int_0^\infty 2s\,\frac{nj(s)}{n-j(s)}\,ds .
$$

For $71\le n\le196$ and $1\le j<n$ the verifier checks $K_j(n-j)/(nj)\le1/3-u$. Integration therefore yields

$$
 \langle(\lambda-2)_+^2\rangle\le16(1/3-u)t. \tag{1}
$$

By Altman's bound on points in convex position, at most $2k+1$ points are hull vertices. The diameter $D_\ast$ satisfies

$$
 m_{D_\ast}\le4\alpha+2u,\qquad \mathbb P_x(a_{x,D_\ast}=0)\ge1-2\alpha-u, \tag{2}
$$

by the support argument in Section 1 of [Order37.md](Order37.md). From the witness count we deduce

$$
 H=[(a-m)^2]\le9C-3+u\big(3-(3-4C-2u)^2\big)<0.185.
$$

The paired truncation in [Paired.md](Paired.md) now gives

$$
 (t-9/8)_+^2\le H\big(8C(1+(9/16)^4)(1+t)^2+16Cu(1+t)\big).
$$

If $t\ge8$, divide by $(1+t)^2$. The left side exceeds $0.58$ and the right side is below $0.577$. Thus $0\le t<8$.

Finally, by centering and the diameter bounds used in Section 1 of [Order37.md](Order37.md), including the first estimate of [Radius.md](Radius.md),

$$
 X^2\le1+\sqrt{(n-1)t},\qquad
 3+t\le D_\ast^2\le4+4\sqrt{(n-6)t/6}. \tag{3}
$$

## 2. A choice of tangent for missing pairs

Let $A>0$ and $G>A+1/(4A)$. For two targets $v,v'$ write $z'=r_v+r_{v'}$. Completing the square in $\sqrt{f_v f_{v'}}$ gives

$$
 A f_v f_{v'}+v\cdot v'\ge A f_v f_{v'}-\sqrt{f_v f_{v'}}\ge-\frac1{4A}.
$$

Since $r_vr_{v'}=f_v f_{v'}-1-z'$, the kernel from Section 3 of [Coupled.md](Coupled.md) satisfies

$$
 G+v\cdot v'+w r_vr_{v'}+jz'
 \ge G-A-\frac1{4A}+(j-A)z'+(w-A)r_vr_{v'} .
$$

The excess in that energy estimate is the negative average of $c_{vv'}$ times this kernel. Using $c^2\le2c$, $\Delta=\mathbb E c_{vv'}$ and the mean square orthogonality of $z'$ and $r_vr_{v'}$ gives an upper bound

$$
 -\Delta\left(G-A-\frac1{4A}\right)
 +\sqrt{2\Delta}\sqrt{2t(j-A)^2+t^2(w-A)^2}.
$$

Thus we can use the energy inequality (5) of [Coupled.md](Coupled.md) with

$$
 \Pi=\frac{t(j-A)^2+t^2(w-A)^2/2}{G-A-1/(4A)}. \tag{4}
$$

## 3. Local and averaged tests

Each record applies to orders $n_0\le n\le n_1$, variance $t_0\le t\le T$ and diameters $D_0\le D_\ast\le K$. Use the local test (7) of [Coupled.md](Coupled.md), with its sign conditions on coefficients and the additional condition $G>A+1/(4A)$ from Section 2. Let $c_0=141/400$. For each record and every order $n$ in its range we verify

$$
 4K_n/n+2/n\le4c_0+2/n_0 .
$$

This numerical comparison lets us use the same diameter coefficients throughout the record. Add to the right side

$$
 \mathbf1_{d=D_\ast}\big(h_D+p_D(4c_0+2/n_0-a)
 +q_D(\mathbf1_{a=0}-1+2c_0+1/n_0)\big),
 \qquad p_D,q_D\ge0 .
$$

This contributes at least $u h_D$ on average by (2). The three multipliers $V,U,\xi$ may use independent functions for the diameter and the ordinary columns, by the fixed-label identities. Their domain is $D_0\le d\le K$ for the diameter and $0\le d\le K$ otherwise.

For $a\ge2$ the verifier may use the angular estimate of Section 3 of [Order37.md](Order37.md). Specifically the lower bound $N=a^2 b^2$ in the local inequality may be replaced by $a^2(1+y-K^2/4)$ where $3d^2>K^2$, or by $a^2(1+y-d^2/4)$ for a diameter column.

As in Section 4 of [Coupled.md](Coupled.md), average the local inequality using (1), (4) and $\alpha\le K_n/n$. This gives

$$
\begin{aligned}
 0\ge M={}&(h-9G)K_n/n+3G(1-u)+u h_D+(1-u)b_0+2u b_3+(2-4u)b_5-(1-3u)\\
 &+t\big((1-u)b_2+b_4+2b_5-u(B+2s)-(1-3u)w-(1-u)\sigma-16(1/3-u)\kappa\big)\\
 &-\tau t^2-\Pi . \tag{5}
\end{aligned}
$$

For each integer $n$ in the record we certify strict positivity at both variance endpoints. This suffices by concavity in $t$. As $U\le0$, the local test is most demanding at $t=T$.

## 4. Exact verification

The numerical records in [orders196.txt](orders196.txt) and the verifier [check_196.cjs](check_196.cjs) are part of the proposed proof. Run `node check_196.cjs` in this directory with a Node.js version supporting BigInt. No external packages are needed.

Each line is a JSON record. The fields `nlo` and `nhi` are the two integer order bounds. The variance endpoints `t` and `T`, all coefficient entries and all function values have scale $S=10^8$. The array `p` lists

$$
 G,w,\kappa,j,b_0,b_1,b_2,b_3,b_4,b_5,B,s,h,\sigma,\tau,h_D,p_D,q_D,A .
$$

The knots `xk` and `dk` and upper diameter bound `cap` have scale 16. The first `nd` elements of `dk` apply to ordinary labels, the remainder to the diameter. The latter list starts at $D_0$ and both lists end at $K$. Interpolate the values `vx`, `ux`, `zi` separately on each list and multiply respectively by $p^2,p^2,p$, with $p=\max(2,\lambda)$, to obtain $V,U,\xi$. The checker verifies the signs and that the domain in $X$ contains the range required by (3). At each order it partitions the variance range at all record endpoints and checks the union of covered diameter intervals against (3).

The Bernstein tests follow Section 4 of [Order37.md](Order37.md) with the row functions omitted. The common scale of the local polynomial is $1024\cdot400 n_0 K_d S^2$ for knot width $K_d$ in sixteenths. For (5), take the integer $D=4A(G-A)-S^2$ with $G,A$ read as scaled integers. The numerator checked by the program is $1200nS^3 D M$. All sign and coverage decisions use exact integer arithmetic.

The full arithmetic ran in V8 with the record text supplied in memory. It inspected 181,497 boxes to depth 30 for 24 records. The smallest endpoint value of $M$ multiplied by $10^8$ and rounded down was 747,701. Strict positivity of $M$ contradicts (5) and excludes the stated orders, subject to review of the proof and calculation.
