# The cases of 51 and 68 points

**Proposed computer-assisted result.** In the Euclidean plane, 51 points with no three collinear determine at least 19 distinct positive distances. For 68 points the corresponding lower bound is 25.

The same 16 records handle both orders. The proof uses the angular estimate for large labels, the convex equality classification and the missing-witness sign test from [Order34.md](Order34.md). The numerical records for order 34 are unnecessary.

## 1. Reduction to the two orders

Let $n\in\{51,68\}$ and $C=6/17$. Suppose a set $P$ contradicts the proposed result. Then $k=D(P)\le Cn$. By [Uniform19.md](Uniform19.md) each set of $m\ge4$ points with no three collinear has at least $\lceil19m/54\rceil$ distances. For $4\le m\le68$ this is at least $6m/17$ except at $m=54$, where [Order54.md](Order54.md) gives 20. Thus $k=Cn$, and deleting $j$ points loses at most $\lfloor Cj\rfloor$ labels when at least four points survive. In particular, two deletions preserve every label.

Use the notation and normalization of [Coupled.md](Coupled.md) with $u=1/n$ and $\alpha=C$. At least two positive labels satisfy $d^2\le4$ by the argument in Section 1 of [Order34.md](Order34.md), since $(1+\sqrt{3(n-1)})/n<1/2$. For $b\ge1$ the number of labels with $d^2>4b$ is at most $\lfloor Cj\rfloor$, where $j=\#\{x:f_x>b\}$. This follows by deleting those $j$ points, using $k-2\le C(n-3)$ if at most three survive. When $0\le b<1$, at least one label remains if two or three survive, so the upper bound $Cj+C$ holds in all cases.

As in Section 1 of [Order37.md](Order37.md), writing $j(s)=\#\{x:r_x>s\}$ gives

$$
 nt\ge\int_0^\infty 2s\,\frac{nj(s)}{n-j(s)}\,ds .
$$

For each order, the verifier checks $\lfloor Cj\rfloor(n-j)/(nj)\le1/3-u$ for $1\le j<n$. Apply the integer estimate at $b=1+s$ and integrate to obtain

$$
 \langle(\lambda-2)_+^2\rangle\le16(1/3-u)t. \tag{1}
$$

## 2. The diameter and the variance range

At most $2k-1$ points lie on the convex hull. Indeed, by the convex equality classification used in Section 2 of [Order34.md](Order34.md), if the hull had at least $2k$ vertices, it would have $2k$ or $2k+1$ vertices lying on a circle. There are at least two interior points, so one of them differs from the center. It sees at most $k-1$ positive distances since only hull vertices realize the diameter. Its distance circles meet the hull circle in at most $2k-2$ points in all, a contradiction.

The support bound for diameter pairs therefore gives

$$
 m_{D_\ast}\le4C-2u,\qquad \mathbb P_x(a_{x,D_\ast}=0)\ge1-2C+u . \tag{2}
$$

By the witness count, $H=[(a-m)^2]\le9C-3+u(3-(3-4C+2u)^2)<0.184$ at both orders. The paired truncation of [Paired.md](Paired.md) with tail error $Cu$ below $b=1$ yields

$$
 (t-9/8)_+^2\le H\big(8C(1+(9/16)^4)(1+t)^2+16Cu(1+t)\big).
$$

If $t\ge9$, divide by $(1+t)^2$. The left side exceeds $0.62$ and the right side is below $0.58$, so $0\le t<9$.

Let $N=68$. In both cases, the spatial bounds from [Order37.md](Order37.md), using the first estimate of [Radius.md](Radius.md), imply

$$
 X^2\le1+\sqrt{(N-1)t},\qquad
 3+t\le D_\ast^2\le4+4\sqrt{(N-6)t/6}. \tag{3}
$$

## 3. The two-order certificate

Use the local inequality (7) of [Coupled.md](Coupled.md). For the diameter column alone add to the right side

$$
 h_D+p_D(4C-2/N-a)+q_D(\mathbf1_{a=0}-1+2C-1/N),
 \qquad p_D,q_D\ge0.
$$

By (2), this contributes at least $u h_D$ on average. The functions $V,U,\xi$ may be chosen independently for the ordinary columns and the diameter column, by the fixed-label identities. There are no row functions. As in Section 3 of [Order37.md](Order37.md), when $a\ge2$ the lower bound $a^2b^2$ can be replaced by $a^2(1+y-K^2/4)$ if $K$ bounds the diameter and $3d^2>K^2$. In the diameter column one may always use $K=d$.

At each record take $T$ to be the upper variance endpoint. For distinct targets $v,v'$, Cauchy–Schwarz on the pair and its complement gives $-2\le r_v+r_{v'}\le\sqrt{2(N-2)T}$. The sign estimate of Section 2 of [Order54.md](Order54.md) applies if $w>0$ and

$$
 G-w-\frac1{4w}+(j-w)z'\ge0,\qquad z'\in\{-2,\sqrt{2(N-2)T}\}.
$$

The checker enforces these inequalities. Consequently we may take $\Pi=0$ in the energy estimate.

Average as in [Order34.md](Order34.md), use (1), and multiply by $n$ to obtain the necessary inequality

$$
\begin{aligned}
 0\ge{}&kh-(9k-3n+3)G+h_D+(n-1)b_0+2b_3+(2n-4)b_5-(n-3)\\
 &+t\big((n-1)b_2+nb_4+2nb_5-B-2s-(n-3)w-(n-1)\sigma\big)\\
 &-n\tau t^2-\frac{16(n-3)}3\kappa t. \tag{4}
\end{aligned}
$$

At each order the right side is concave in $t$. We verify strict positivity at both variance endpoints. For the local polynomial, $U\le0$ allows checking at $T$.

## 4. Verification and search

The data [orders68.txt](orders68.txt) and the exact verifier [check_68.cjs](check_68.cjs) are part of the proof. Run `node check_68.cjs` from this directory using Node.js with BigInt. No packages are needed.

Each record is a JSON line with fields `nlo` and `nhi` giving the two orders, `t` and `T` the variance range and `p` the coefficient list

$$
 G,w,\kappa,j,b_0,b_1,b_2,b_3,b_4,b_5,B,s,h,\sigma,\tau,h_D,p_D,q_D .
$$

The interpolation, scaling and Bernstein tests are those of Section 4 of [Order37.md](Order37.md) with the row functions omitted. The common scale of the local polynomial is $1024 N K_d S^2$ for $S=10^8$ and knot width $K_d$ in sixteenths. After multiplying the sign test by $4w$, put $Q=4w(G-w)-1$ and $Z=4w(w-j)$. The verifier requires $Q+2Z\ge0$ and, for $Z>0$, also $Q\ge0$ and $Q^2\ge 2(N-2)TZ^2$.

The full arithmetic ran in V8 with the same records supplied in memory. It inspected 90,779 boxes to depth 21, covering $[0,9]$ at both orders. The minimum right side of (4) at the tested endpoints, divided by $n$, multiplied by $10^8$ and rounded down, was 74,634. This contradicts (4), proving the proposed results subject to review.

The optional [search_68.cjs](search_68.cjs) contains the floating-point search and parameters. Run `node search_68.cjs > candidate68.txt` and then `node check_68.cjs candidate68.txt` to generate and test a fresh set of records. Use `node search_68.cjs 2` to print only the candidate for zero-based job 2. The method alternates dual simplex steps with adding violated constraints from a grid of cells. It then reserves part of the fitted margin for rounding and for the gaps between sampled cells. Search output can depend on numerical behavior. Only the exact checker certifies the continuous domain.
