# Why the unrestricted small-shift estimate fails

The original estimate proposed in section 2 asked for a shift of small variation for **every** dense increasing list. This is false. The finite packing theorem still holds. This written counterexample concerns an auxiliary hypothesis and does not refute Erdős 357.

Take $n=2m$, $d=3$ and $a_i=2i-1$ for $1\le i\le m$. Then $dm>n$ and the prefix marks are
$$
 A=\{i^2:0\le i\le m\},\qquad M=m+1,\qquad q=4m^2+1.
$$
Write $R(t)$ for the number of solutions to $x-y-a+w=t$ with $x,y,a,w\in A$ modulo $q$, and $r(t)$ for the number of differences equal to $t$. For
$$
 U(z)=\#\{(x,y,w)\in A^3:x-y+w=z,\ x\ne y,\ w\ne y\}
$$
we have $\sum_{a\in A}U(a+t)=R(t)-(2M-1)r(t)$. In the definition of $L(t)$ take the test set $E=A$. Since $r(0)=M$,
$$
 L(t)\ge R(0)-R(t)-(2M-1)M.
$$
We show $R(0)\gg m^2\log m$ and $\max_{t\ne0}R(t)=o(m^2\log m)$. Thus **every nonzero shift** has $L(t)\gg m^2\log m$, far above the proposed bound $M^2/(128d^2)$.

## Many solutions at zero

The integer expression lies between $-2m^2$ and $2m^2$, so each congruence is exactly the equality with the centered integer representative of the shift. Parameterize the equality at zero as
$$
 (i-j)(i+j)=(k-l)(k+l),\qquad 0\le i,j,k,l\le m.
$$
For each power of two $R$ from a sufficiently large absolute constant up to $m/100$, choose coprime integers $u,v$ in $[R,2R)$. There are $\gg R^2$ choices. Indeed the number of pairs with a shared divisor is at most
$$
 \sum_{s=2}^{2R}(R/s+1)^2\le \tfrac34 R^2+O(R\log R),
$$
using $\sum_{s\ge2}1/s^2\le1/4+\int_2^\infty x^{-2}\,dx$.

Choose even positive integers $b\le m/(16R)$ and $m/(3R)\le c\le m/(2R)$ independently. Set
$$
 i-j=bu,\quad k-l=bv,\quad i+j=cv,\quad k+l=cu.
$$
Each sum lies between $m/3$ and $m$ and each difference is at most $m/8$. Evenness gives integer indices in the required range. The two products equal $bcuv$. The quadruple recovers $b$ as the greatest common divisor of the two positive differences, then $u,v,c$ and their dyadic scale. Thus every scale supplies $\gg R^2(m/R)^2$ distinct solutions. Summing proves the lower bound.

## Few solutions at every other shift

For a centered nonzero $t$ write $i-j=bu$, $k-l=bv$ with $b>0$ and $\gcd(|u|,|v|)=1$. Necessarily $b$ divides $|t|$. For fixed $u,v,b$ the possible sums $s=i+j$, $s'=k+l$ lie in $[0,2m]$ and satisfy $us-vs'=t/b$. The lattice solutions along the line are spaced by $(v,u)$, so there are at most $1+2m/D$ possibilities, where $D=\max(|u|,|v|)\ge1$. This includes a zero component. At each $D$ there are at most $8D$ choices of direction. Hence
$$
 R(t)\le\sum_{b\mid |t|}\sum_{1\le D\le m/b}8D(1+2m/D)
 \ll m^2\sum_{b\mid |t|}\frac1b.
$$
If an integer $s$ has $\tau(s)$ divisors, its reciprocal divisor sum is at most $1+\log\tau(s)$ by listing the divisors in increasing order. For every $\varepsilon>0$, $\tau(s)\le C_\varepsilon s^\varepsilon$. Indeed for primes $p\ge 2^{1/\varepsilon}$ each factor $a+1$ is at most $2^a\le p^{a\varepsilon}$. For each of the finitely many smaller primes the ratio $(a+1)/p^{a\varepsilon}$ is bounded over all $a$. Taking logarithms and then letting $\varepsilon$ tend to zero gives the claimed uniform little-oh for $1\le s\le2m^2$.

## Consequence

A valid list has $R(0)=2M^2-M$. It suffices to investigate the restricted class $R(0)\le2M^2$, which excludes this example for all sufficiently large $m$. This restriction is weaker than validity. It allows up to $M/2$ ordered equalities between different positive blocks. I have no proof of the resulting shift estimate.

The squares already have genuine collisions, for example $4^2-0^2=5^2-3^2$. This is why a sufficient hypothesis quantified over all increasing lists can fail even if the original conjecture holds.
