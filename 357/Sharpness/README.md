# Sharpness of the large-jump count for cyclic Sidon sets

The [large-jump refinement](../README.md#a-refinement-using-the-number-of-large-jumps) forces nearly $2M$ large jumps in any sufficiently dense cyclic Sidon set. The following example shows that the leading constant cannot be increased. **It does not give a counterexample to Erdős 357.**

## Example and exact counts

Let $p\ge5$ be prime, $M=p-1$, $N=pM$, and $g$ a primitive root modulo $p$. Use the Chinese remainder isomorphism to view $\mathbb Z/N\mathbb Z$ as $G=\mathbb Z/M\mathbb Z\times\mathbb F_p$. Take the classical **Ruzsa construction**
$$
 A=\{(i,g^i):i\in\mathbb Z/M\mathbb Z\}.
$$
See [Constructions of Generalized Sidon Sets, section 2.2.1](https://arxiv.org/pdf/math/0408081#page=6) for the underlying set.

Write $\iota(h)=1$ if both coordinates of $h$ are nonzero and $0$ otherwise. Every nonzero $h=(u,v)$ occurs as an ordered difference exactly $\iota(h)$ times. Indeed a representation with indices $j+u,j$ requires $g^j(g^u-1)=v$. This has exactly one solution for $j$ when $u\ne0$ and $v\ne0$, and none for a nonzero difference on either axis.

For the corrected count
$$
 U(z)=\#\{(x,y,w)\in A^3:x-y+w=z,\ x\ne y,\ y\ne w\},
$$
the exact formula for $z=(a,b)$ is
$$
 U(z)=(M-2)(1-1_A(z))+1_{b=0}.
$$
For $z\in A$, uniqueness forces every representation to be trivial. Otherwise fix $w=(i,g^i)$ and use the difference formula for $z-w$. The single index $i=a$ is forbidden. When $b\ne0$ the index satisfying $g^i=b$ is also forbidden and is distinct from $a$. No surviving representation has $w=y$, since that would imply $z=x\in A$.

For every $h\ne0$, a change of membership in $A$ between $z$ and $z+h$ gives a jump of size at least $M-2$. All other jumps have size at most one. Therefore
$$
 \#\{z:|U(z+h)-U(z)|>1\}
 =|A\mathbin{\triangle}(A-h)|=2M-2\iota(h).
$$
In particular, the leading constant $2$ in the lower bound is sharp for general cyclic Sidon sets, even for shifts of arbitrarily large order. The same count holds with threshold $cM$ for any fixed $0<c<1$ and sufficiently large $M$. The statement persists at lower fixed densities by embedding $G$ in $\mathbb Z/(kN)\mathbb Z$ via $x\mapsto kx$, for fixed $k$, and taking shifts within the image. The triple count vanishes off the image.

The maximum in the packing argument can also be evaluated. For $h=(u,v)\ne0$ it equals
$$
 L(h)=(M-\iota(h))(M-2)+1_{v\ne0}+\iota(h).
$$
There are $M-\iota(h)$ positive jumps from leaving $A$. Exactly one of them has the additional unit of height if $v\ne0$, since exactly one point of $A$ has second coordinate $-v$. If $\iota(h)=1$, the largest $M$ jumps include one more jump of height one. Such a site exists since $M-1$ of the points with second coordinate $-v$ are outside $A$ and move to the zero row. If $\iota(h)=0$, the exits already fill the $M$ positions. Applying the same argument to $-h$ gives the magnitude of the sum of the $M$ most negative jumps.

## Why no cut gives the required gaps for large primes

The following argument works for any cyclic Sidon set with $M$ points in $N=M(M+1)$ residues. It shows that no rotation of the points can have strictly increasing consecutive gaps in the ordinary integer order for sufficiently large $M$.

Let $B$ be an interval of $H=\lfloor M^{5/3}\rfloor$ residues and $r(x)$ the number of representations as $a+b$ with $a\in A,b\in B$. Distinct nonzero differences give
$$
 \sum_x r(x)^2\le MH+H(H-1),\qquad
 \sum_x(r(x)-MH/N)^2\le MH+H^2/(M+1).
$$
For any arc $I$ of $D$ residues, $I+B$ has at most $D+H$ residues and the sum of $r$ over it is at least $H|A\cap I|$. Cauchy–Schwarz thus gives the uniform estimate
$$
 |A\cap I|\le \frac{M(D+H)}N+\sqrt{N(M/H+1/(M+1))}
 =\frac{MD}N+O(M^{2/3}).
$$

In a cut with strictly increasing gaps $d_1,\ldots,d_{M-1}$, put $k=\lfloor(M-1)/2\rfloor$. The values $d_i-i$ are nondecreasing. Comparing their first $k$ average with their full average yields
$$
 \sum_{i=1}^k d_i
 \le \frac{k}{M-1}\sum_{i=1}^{M-1}d_i-\frac{k(M-1-k)}2
 \le \frac N2-\frac{M^2}8+O(M).
$$
The arc containing these first $k+1$ marks, from the first through the last inclusive, thus has at most $3N/8+O(M)$ residues. The preceding uniform estimate allows at most $3M/8+O(M^{2/3})$ points there, contradicting $k+1\ge M/2$ for large $M$.

## Independent finite check

Run `node CheckJumps.js` from this directory. [The verifier](CheckJumps.js) enumerates triples directly, then tests the jump count and maximum displacement at every nonzero shift for ten primes. [Results.txt](Results.txt) records 4,512 such tests in total. The computation illustrates the identities. The general proofs here are by hand.
