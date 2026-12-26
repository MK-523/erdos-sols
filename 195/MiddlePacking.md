# One leading residue in each outer block forces many progressions

Let $m$ be any positive multiple of four and $n\ge16m$. In affine integer coordinates, consider three windows

$$
A=[0,n),\qquad B=[-2n,0),\qquad C=[n,4n).
$$

Suppose their entries occur in the order $A,B,C$. Other entries may appear in between. In $A$, all entries of some residue $r$ modulo $m$ precede every entry of every other residue. In $C$ the same holds for a possibly different residue $s$. **There are no restrictions on the order within $B$, within a leading class, or among the remaining entries of either outer window.**

**Theorem.** There are at least

$$
K=\left\lfloor\frac{n}{4m}\right\rfloor-3
$$

pairwise disjoint ordered four-term arithmetic progressions. More generally, if the hypotheses hold after exempting $E$ entries from the windows, at least $K-E$ disjoint progressions use only nonexempt entries.

For $m=4$, the result rules out repairing these orders by changing or omitting $o(n)$ entries. It also applies to nonbinary permutations of residue classes for any fixed radix divisible by four. [OddRadix.md](OddRadix.md) treats two complete priority orders with an odd factor in the radix under different window assumptions. Arbitrary orders need not have a leading residue at all.

## Proof

Call a point good if it is not exempt. Choose $h$ with

$$
n\le4h<n+4m.
$$

This range allows any prescribed residue of $h$ modulo $m$. In both cases below we use slots $j$ representing the numbers $v+jh$, with $0\le v<mK$. We have $v<h$ and $v+3h<n\le v+4h$. Also $6h\le2n$ and $10h\le4n$ since $n\ge16m$. Thus slots $-6,-3,-1$ lie in $B$, slots $0,1,2,3$ in $A$, and slots $4,5,9$ in $C$.

**Same parity.** If $r,s$ have the same parity, choose $2h\equiv s-r\pmod m$ with $h\not\equiv0\pmod m$. For $r=s$ use $h\equiv m/2$. Take $v\equiv r-2h\pmod m$. Then slots $2,3,4,5$ form an ordered progression if all are good. Slots $2,4$ have the leading residues in their windows and slots $3,5$ do not.

**Opposite parity.** Choose $h\equiv s-r\pmod m$ and $v\equiv r-3h\pmod m$. Consider three progressions of slots.

$$
\begin{aligned}
&3,\quad 1,\quad -1,\quad -3,\\
&3,\quad 0,\quad -3,\quad -6,\\
&-6,\quad -1,\quad 4,\quad 9.
\end{aligned}
$$

Suppose all these entries are good. Slot $3$ has residue $r$ and precedes slots $1,0$. Their residues differ from $r$ because $h$ is odd and $4\mid m$. Similarly slot $4$ has residue $s$ and precedes slot $9$. If neither of the first two progressions occurs in order, then slot $-3$ precedes $-1$ and slot $-6$ precedes $-3$. Hence the third progression occurs in order.

**Counting.** In either case take all $K$ shifts $v=u+mi$ for $0\le i<K$, where $0\le u<m$ is the prescribed residue of $v$. Every entry for shift $v$ is congruent to $v$ modulo $h$. Since the shifts are distinct and all less than $h$, the different sets of slots are disjoint. Each exempt point can spoil at most one shift. This proves the theorem.

## Verification

[MiddlePacking.lean](MiddlePacking.lean) proves the progression-or-exception alternative for every shift in `packing` and the separation of different shifts in `disjoint`. The parameter `count` may be any integer satisfying $4m\cdot\mathrm{count}+12m\le n$. The numerical bound after counting exempt entries is the written deduction above. Run `lean MiddlePacking.lean` with Lean 4.33.1. Only the standard library is needed.
