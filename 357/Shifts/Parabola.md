# A strictly convex limit does not suffice

Here is a concrete obstruction to proving Erdős 357 by passing to a smooth limiting shape. It even satisfies a large collection of exact inequalities for blocks. All finite statements below are proved in Parabola.lean.

Let $p\ge 29$ be prime. Take the classical Erdős–Turán Sidon construction
$$
 B_j=2pj+(j^2\bmod p),\qquad 0\le j<p.
$$
For a source for the base construction see [Cilleruelo and Lê, page 6](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/On%20a%20question%20of%20Sarkozy%20-%20revision%204.pdf#page=6). We take a subsequence via
$$
 j_i=i+\lfloor i^2/p\rfloor,\qquad
 S_i=B_{j_i},\qquad 0\le i\le\lfloor p/2\rfloor .
$$
Set $a_i=S_i-S_{i-1}$ for $i\ge1$, and $n=5p$. Then this list has length asymptotic to $n/10$, with $p<a_i<5p$. All its positive consecutive sums are distinct.

To see this, a repeated difference $B_j-B_i=B_l-B_k$ with $j>i,l>k$ forces $j-i=l-k$, since the residual differences have magnitude less than $p$. Modulo $p$ it also gives $(j-i)(j+i)=(l-k)(l+k)$. Cancel the nonzero difference and use that $2$ is invertible to obtain $i=k,j=l$. The indices $j_i$ are strictly increasing, are below $p$ in the given range and advance by either one or two. This proves distinctness and the gap bounds.

The rescaled marks uniformly approach the strictly convex function $2t+2t^2$ on the mesh $t=i/p$. Indeed
$$
 -2p<S_i-(2pi+2i^2)<p.
$$
There is also an exact comparison. Whenever $i,h,d$ are nonnegative integers with $i+h+d\le\lfloor p/2\rfloor$,
$$
 2hd\ge3p\quad\Longrightarrow\quad
 S_{i+d+h}-S_{i+d}>S_{i+h}-S_i .
$$
The translated block increases by $4hd$ in the quadratic model and the error is strictly less than $6p$ in absolute value. In particular every pair of adjacent disjoint blocks of equal length $h\ge\sqrt{3p/2}$ is ordered correctly. This is Profile357.wide.

**Why this is not a counterexample.** Put $r=\lfloor\sqrt{p-1}\rfloor$. Then $r+2\le p/2$ and
$$
 r^2<p\le(r+1)^2<(r+2)^2<2p.
$$
The three subsequence indices are $r,r+2,r+3$. The gap from $S_r$ to $S_{r+1}$ exceeds $3p$, while the next is smaller than $3p$. Profile357.reversal verifies this failure of strict increase.

Thus even if a proposed proof establishes a strictly convex limiting shape, gaps comparable to $n$, and all block comparisons with $hd\ge3n/10$, these properties together still permit positive density and distinct sums. The original hypothesis also requires all the short-range comparisons.
