# Two choices of forbidden centers force many ordered triples

Let $t:\mathbb Z\to\mathbb N$ be any injective rank. A triple with center $c$ and signed step $h$ is ordered when
$$
t(c-h)<t(c)<t(c+h).
$$
Choose a residue $s$ modulo four. Consider the following two kinds of triples.

* The step is odd and the center has parity opposite to $s$.
* The step is twice an odd number and the center is congruent to $s$ modulo four.

**Theorem.** For each positive integer $n$ and every sufficiently large positive $b$ of parity opposite to $s$, at least one of the following holds.

1. There are $n$ ordered triples of the first kind centered at $b$.
2. There are $n$ ordered triples of the second kind centered at a single $v$ with $t(v)<t(b)$ and $|v|\ge 2b$.

In either alternative, all $n$ steps have the same sign and their absolute values are distinct and lie in a single interval $[D,D+8n)$ with $D\ge b$. In particular the set of absolute steps of the two kinds together has upper Banach density at least $1/8$.

No block or growth hypothesis is needed. One may apply the theorem in any affine copy of the integers by using the rank $z\mapsto t(x+qz)$ for $q\ne0$.

## Why these centers matter

In a four-term progression of odd step the two middle terms have opposite parity. If all ordered triples of the first kind were excluded, one of the two consecutive triples would prevent that progression. For a step twice an odd number, the middle terms differ by two modulo four. Inside the parity of $s$, excluding triples of the second kind would again prevent the progression.

The theorem rules out imposing these two choices of forbidden centers simultaneously, even with an exceptional set of absolute gaps of upper Banach density below $1/8$. The conclusion concerns triples. It leaves open the possibility of avoiding all four-term progressions by a different rule.

## Proof by reflection

Use the $2n$ negative integers
$$
u_i=((s+2)\bmod 4)-4-4i,\qquad 0\le i<2n.
$$
They lie in $[-8n,0)$ and are all congruent to $s+2$ modulo four. Since $t$ is injective with natural values, only finitely many points have rank at most $\max_i t(u_i)$. Choose $b>8n+4$ of parity opposite to $s$ large enough that every point of absolute value at least $b$ occurs after all $u_i$.

Consider the points $v$ congruent to $s$ modulo four with $|v|\ge 2b$ and $t(v)<t(b)$. If there are none, then every $2b-u_i$ occurs after $b$ because it belongs to that residue and exceeds $2b$. Thus all $u_i,b,2b-u_i$ are ordered triples of the first kind. Their steps $b-u_i$ form a progression of spacing four.

Otherwise take such a $v$ with largest absolute value. It exists because only finitely many points precede $b$. For each $u=u_i$ reflect $u$ about $v$ and then about $b$, giving
$$
y=2v-u,\qquad w=2b-y=2b-2v+u.
$$
We have $w\equiv s\pmod 4$ and $|w|>|v|$. Indeed, if $v\ge 2b$, then $w<-v$ since $u<0$. If $v\le-2b$, then $w>-v$ since $u>-b$. Maximality forces $t(b)<t(w)$.

As $t(u)<t(v)<t(b)$, there are two possibilities for each index.

* If $t(v)<t(y)$, the triple $u,v,y$ is ordered with step $v-u\equiv 2\pmod 4$.
* If $t(y)<t(v)$, the triple $y,b,w$ is ordered with odd step $b-2v+u$.

At least $n$ indices give the same case. In each case all candidate steps have the same sign because $|v|\ge 2b$ and $-b<u<0$. Their magnitudes are at least $b$ and form, before selecting the indices, a progression of $2n$ values at spacing four. Its diameter is $8n-4$. This proves the theorem.

## Verification

[Reflection.lean](Reflection.lean) contains the reflection alternative as `cover`. Lean checked that theorem in the original working file using only standard axioms. This copy was transcribed from the checked proof and needs a fresh run of `lean 195/Reflection.lean` from the parent directory to confirm the transcription. The counting and density deductions above are written proofs.
