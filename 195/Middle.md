# Allowing an arbitrary middle block

Suppose a rank function $t$ is injective and lists the following windows in the order $A,B,C$, possibly with other values between them. Use affine coordinates on an integer progression, with the origin at the nearest representative on the first side of the cut.

$$
A=[0,n),\quad B=[-n-9,0),\quad C=[n,2n+6],\qquad n\ge32.
$$

**Theorem.** If $A$ lists one parity $p$ before the other and splits parity $p$ into its two residue classes modulo four, one before the other, then **either $C$ interleaves its parities or there is an ordered four-term progression**. The order of $B$ is arbitrary. The order inside the second parity of $A$ is also arbitrary.

This strengthens the [three-block obstruction](ThreeBlocks.md) for the case of a freely reordered middle block. In that setting the windows are available whenever $n\ge32$. Indeed if the spacing is $q$ and the initial maximum is $M\ge (n-1)q$, each representative required on the second side has magnitude at most $(n+9)q$, and each required on the first side has magnitude at most $(2n+7)q$. Both bounds are at most $5M$. Here $M$ includes the first block.

## Proof

Assume there is no ordered four-term progression. Suppose $C$ also puts one parity before the other. That parity must be $1-p$. Otherwise take $b\in\{n-2,n-1\}$ of parity $1-p$. Then $b-3,b,b+3,b+6$ occur in order, since the first pair is in $A$ and the second is in $C$.

Write $p+2r$ for the first residue modulo four in $A$, with $r\in\{0,1\}$. Choose the unique integers $x,z,y$ in the indicated intervals with these residues.

$$
\begin{aligned}
1\le x\le4, &\qquad -x\equiv p+2r\pmod4,\\
\lfloor n/2\rfloor+x-3\le z\le\lfloor n/2\rfloor+x,
&\qquad -z\equiv p+2(1-r)\pmod4,\\
n+2x\le y\le n+2x+1, &\qquad -y\equiv 1-p\pmod2.
\end{aligned}
$$

Then $0<x<z<y$, and $-y,-z,-x$ all lie in $B$. Consider two progressions.

$$
\begin{aligned}
&2z-3x,\quad z-2x,\quad -x,\quad -z,\\
&2y-3z,\quad y-2z,\quad -z,\quad -y.
\end{aligned}
$$

Their first pairs lie in $A$. For the upper bounds, $2z-3x\le n-x$ and $2y-3z\le 2n-3\lfloor n/2\rfloor+x+11$. For $n=33$ and $x=4$ the condition on $x$ forces $p=0$, hence $y=n+2x$, saving two in the latter bound. For every other case the bounds already give at most $n-1$. The lower bounds follow from $z\ge2x$ and $y\ge2z$.

The first pair of the first progression has the residues of $-x,-z$ modulo four, in that order, because $z-x$ is even. The first pair of the second progression has the parities of $-z,-y$, respectively. Thus both first pairs occur in order. To avoid a progression we need $t(-z)<t(-x)$ and $t(-y)<t(-z)$. By transitivity $t(-y)<t(-x)$.

Finally,
$$
-y,\quad -x,\quad y-2x,\quad 2y-3x
$$
is an ordered progression. Its last pair lies in $C$, has parities $1-p,p$ and hence occurs in order. This contradiction proves the theorem.

[Middle.lean](Middle.lean) checks the proof including the endpoint estimates. Run `lean Middle.lean` with Lean 4.33.1. The affine transfer follows from `affine` in [ThreeBlocks.lean](ThreeBlocks.lean).
