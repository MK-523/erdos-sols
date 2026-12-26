# Even small fixed excess energy can obstruct every shift

The [square-prefix example](Squares.md) has very large additive energy. One might try allowing a fixed amount of excess energy beyond $2M^2$ in the revised criterion. The following written argument shows a limitation of that idea. It does not disprove the threshold $2M^2$ used in Jump.lean.

**Claim.** Given any $\varepsilon>0$, there is a fixed integer $d$ such that, for arbitrarily large $m$, some strictly increasing list of $m$ positive integers at most $n$ satisfies $dm>n$ and
$$
 R(0)\le (2+\varepsilon)M^2,\qquad
 L(t)>\frac{M^2}{128d^2}\quad\text{for every nonzero }t.
$$
Here $M=m+1$ and the group and counts are as in the [project notes](README.md). The density parameter $d$ may depend on $\varepsilon$. This does not exclude bounds with an excess that decreases with $d$.

## 1. A short prefix and a random linear perturbation

Choose a small constant $c>0$ and then a large fixed integer $D\ge10$. Put
$$
 K=\left\lfloor\frac{cM}{\sqrt{\log M}}\right\rfloor,\qquad
 S_i=i^2+\lfloor\beta\max(i-K,0)\rfloor,\qquad 0\le i\le m.
$$
Choose $\beta$ uniformly on $[DM,2DM]$. The increments of the floor term on the tail are either $\lfloor\beta\rfloor$ or $\lceil\beta\rceil$, and the square increments rise by two. Thus the successive differences of $S_i$ are strictly increasing positive integers. Take $n=(2D+3)M$ and $d=2D+5$. All differences are at most $n$, and $dm>n$ for large $M$. Write $P$ for the marks with indices $0,\ldots,K$ and $T$ for the remaining marks. There is no wrapping in energy equalities modulo $q=2mn+1$.

For a set $B$ of marks let $R_B(t)$ count shifted differences of differences, $r_B(v)$ its difference counts and $E(B)=R_B(0)$. The square arguments give absolute constants $b_1,b_2>0$ such that
$$
 b_1c^2 M^2\le E(P)\le b_2c^2 M^2,\qquad
 \max_{t\ne0}R_P(t)=o(M^2).
$$
Indeed the lower bound and shifted estimates follow directly from [Squares.md](Squares.md), taking the prefix length $K$. For the upper bound at zero, the primitive-direction count in that note can be summed over every common divisor $1\le b\le K$, giving $O(K^2\log K)$ in addition to the $(K+1)^2$ cases with both differences zero. Shifts outside the centered range $[-2K^2,2K^2]$ have zero count.

## 2. Expected energy of the tail

A positive difference between tail marks of index distance $h$ and starting index $i$ equals
$$
 h(2i+h)+\beta h+e,\qquad |e|<1.
$$
Two equal positive differences of the same length have identical starting indices by strict increase. Consider lengths $h>k$ with $\ell=h-k$. Equality for starts $i,j$ requires
$$
 |h(2i+h)-k(2j+k)+\beta\ell|<2.
$$
Hence $DM\ell\le2Mk+2$ and $\ell\le3h/D$ for large $M$. In particular $k\ge h/2$. For fixed $h,k,i$, the allowed centers for $2kj$ occupy an interval of length $DM\ell+4$. There are $O(1+DM\ell/h)$ possible $j$, each with probability at most $4/(DM\ell)$. This gives an expected $O(1/h)$ equalities per $h,k,i$. Summing over at most $M$ starts and at most $3h/D$ choices of $\ell$ for each $h\le M$, then accounting for both orders and signs, yields
$$
 \mathbb E E(T)\le2|T|^2+O(M^2/D).
$$
The random excess $E(T)-(2|T|^2-|T|)$ is nonnegative and has expectation $O(M^2/D)$.

## 3. Mixed terms

Set $J=\sum_v r_P(v)r_T(v)$. The zero term is $O(KM)$. For a fixed positive prefix difference $v$, a tail representation of length $h$ requires
$$
 DMh-1\le v\le(2D+2)Mh+1.
$$
When possible, the allowed positive lengths lie in an interval of bounded endpoint ratio. For each start the probability of that value is at most $2/(DMh)$. Summing over the at most $M$ starts and using the bounded reciprocal sum of the allowable $h$ gives $O(1/D)$. The same bound holds for negative differences. Therefore $\mathbb E J=O(KM+K^2/D)=o(M^2)$.

By Markov's inequality, with each nonnegative quantity bounded by four times its expectation, some realization satisfies both $E(T)\le2|T|^2+O(M^2/D)$ and $J=o(M^2)$. Fix such a choice.

For clarity, average over the $q$ frequencies with mass $1/q$ each and write $\widehat B$ for the unnormalized exponential sum over $B$. Orthogonality gives
$$
 E(B)=\mathbb E_r|\widehat B(r)|^4,\qquad
 J=\mathbb E_r|\widehat P(r)|^2|\widehat T(r)|^2.
$$
Every mixed four-factor count at any shift is at most one of $J$, $\sqrt{JE(P)}$ and $\sqrt{JE(T)}$ by taking absolute values and applying Cauchy–Schwarz. Each is $o(M^2)$, uniformly in the shift. Consequently for $A=P\cup T$,
$$
 E(A)\le (2+b_2c^2+O(1/D)+o(1))M^2.
$$

## 4. Large changes persist

Sum $U_A(z)$ over $z=a+t$ for $a\in P$, where $U_A$ is the corrected triple count. In the unrestricted count every summand involving any tail mark gives a mixed four-factor correlation after summation. There is no contribution with all four marks in $T$ because $a\in P$. The correction has magnitude at most $(2M-1)|P|=o(M^2)$. Thus
$$
 \sum_{a\in P}U_A(a+t)=R_P(t)+o(M^2)
$$
uniformly in $t$. For every nonzero $t$ the sum of $U_A(a)-U_A(a+t)$ over $P$ is at least $(b_1c^2-o(1))M^2$.

Pad $P$ to an $M$-element test set by adding uniformly selected points from its complement. The difference sums to zero on the entire group. Hence the expected padded sum equals the original sum times $(q-M)/(q-|P|)=1-o(1)$. Some test set attains at least the expectation, as allowed in the maximum defining $L(t)$.

Finally take $c$ small enough that $b_2c^2<\varepsilon/3$, then $D$ large enough that the energy error is below $\varepsilon/3$ and $1/(128d^2)<b_1c^2/2$. All bounds now hold for sufficiently large $M$. The square prefix contains collisions, so these examples have no bearing on whether a dense valid list exists.
