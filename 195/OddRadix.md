# Two windows rule out an odd factor in the radix

Let $m>0$ and $D\ge0$ be integers. In affine integer coordinates consider two windows
$$A=[-D-3m,-1],\qquad B=[D,2D+4m-1].$$
Assume every point of $A$ occurs before every point of $B$. In each window the $m$ residue classes modulo $m$ have a strict priority order. Each window can choose its own order and arrange points within a class arbitrarily.

**Theorem.** If $m$ has an odd divisor greater than one, there is an ordered four-term arithmetic progression with two points in each window.

This includes ternary orders, and mixed radices such as six or twelve. The assertion concerns a common modulus with an entire residue class placed before the next within each window. Arbitrary interleavings remain possible outside this hypothesis.

## Proof

Write $p,q$ for the priority rankings in $A,B$, evaluated periodically modulo $m$, with smaller numbers earlier. For any integers $x,v$, the comparisons
$$p(x-2v)<p(x-v),\qquad q(x)<q(x+v)$$
suffice for a progression. Indeed take $b\in[-m,-1]$ of residue $x-v$ and $s\in[D+m,D+2m-1]$ of residue $v$. The progression $b-s,b,b+s,b+2s$ lies in the required windows and has exactly the indicated residues.

Suppose no such progression exists. Write $m=hu$ with $h>1$ odd. If $q(x)<q(x+u)$, the first comparison must fail at $v=u$. Hence
$$p(x-u)<p(x-2u).$$
Use the same crossing test with third residue $x-3u$ and step $-u$. The first comparison now holds. The second must fail, giving
$$q(x-4u)<q(x-3u).$$
Thus every ascent of the form $q(x)<q(x+u)$ propagates by translation through $-4u$.

Start with $x$ of minimum $q$-rank. The first ascent holds because $0<u<m$. Since $h$ is odd, some positive integer $k$ satisfies $4k\equiv1\pmod h$. After $k$ translations the ascent is $q(x-u)<q(x)$, contradicting minimality.

## Application

Under the [three-block hypotheses](ThreeBlocks.md), take $D=n$ and use only the second and third blocks. If $n\ge\max(5,m)$, their coverage includes both displayed windows. No assumption is needed on the first block's internal order. In particular a repair cannot keep a ternary residue order in both later windows, even if it allows many ordered triples.

[OddRadix.lean](OddRadix.lean) proves the window theorem as `odd_divisor` using only the Lean standard library. Run `lean OddRadix.lean` with Lean 4.33.1. Affine transport of the resulting progression is checked separately in [ThreeBlocks.lean](ThreeBlocks.lean).
