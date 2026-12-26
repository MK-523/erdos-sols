# Two arbitrary residue rankings must be opposite binary orders

Keep the [two-window setup](OddRadix.md). The integer windows
$$A=[-D-3m,-1],\qquad B=[D,2D+4m-1],\quad D\ge0,$$
occur in that order. Each window ranks its residue classes modulo $m$ by its own permutation. The orders within individual residue classes are arbitrary. Write $p(x)$ and $q(x)$ for the priority ranks of $x\bmod m$ in $A$ and $B$, respectively.

**Rigidity theorem.** If the two windows avoid ordered four-term progressions, then $m$ is a power of two. Moreover, the two priority rankings are binary orders with opposite child preferences at **every** node.

Explicitly, for each $s=2^j<m$ and each $r$, one parity of $y$ in the class $r+sy$ must come first in $p$, and the other parity must come first in $q$. These comparisons determine the rankings completely. No claim is made about gaps divisible by $m$.

The odd-factor exclusion is proved in [OddRadix.md](OddRadix.md). Here is the additional argument that rules out nonbinary rankings even for power-of-two moduli.

## No modular triple can be ordered

Choose any starting residue $x$ and step $v$. Abbreviate $p_i=p(x+iv)$ and $q_i=q(x+iv)$. Suppose there is no ordered four-term progression.

Whenever $p_i<p_{i+1}$, the crossing test gives $q_{i+3}<q_{i+2}$. Applied to the reversed step, the same test forces $p_{i+4}<p_{i+5}$. Thus an ascent propagates forward by four positions. Each comparison is strict because distinct neighboring residues have different ranks.

A chain $p_i<p_{i+1}<p_{i+2}<p_{i+3}$ is impossible. Choose a signed representative $v'$ of the step with $2|v'|\le m$, and realize the second term in $[-2m,-m-1]$. The other three terms then lie in $A$, so the chain gives an ordered progression internally.

Suppose $p_0<p_1<p_2$. Propagation gives both
$$p_4<p_5<p_6\quad\text{and}\quad p_8<p_9<p_{10}.$$
Avoiding the internal chains forces $p_7<p_6$ and $p_8<p_7$. Applying the crossing test twice in the reverse direction yields $q_4<q_5<q_6$. But the comparison $p_0<p_2$, with step $2v$, gives $q_6<q_4$. This proves that no three successive $p$-ranks at any modular step are strictly increasing. Reversing the step also excludes a strict decrease.

## The preferred parity at every node

Restrict to $P(y)=p(r+sy)$, with $m/s=2^k$ and $k\ge1$. Pick $u$ of minimum $P$-rank. For every odd $v$, consecutive ranks along $u,u+v,u+2v,\ldots$ are distinct. Their comparisons must alternate by the preceding result, starting with an ascent. Thus
$$P(u+2jv)<P(u+(2j+1)v)\qquad(j\ge0).$$
For any $y$ of the parity of $u$ and $z$ of opposite parity, put $v=z-y$. The congruence $jv\equiv(y-u)/2\pmod{2^k}$ has a nonnegative solution since $v$ is odd. The displayed comparison then gives $P(y)<P(z)$.

Finally, $3y-2z$ has the preferred parity and $2y-z$ the other. Their comparison in $P$ forces $q(r+sz)<q(r+sy)$ by the crossing test. This proves opposition at every node.

The theorem narrows the two-window model to ordinary binary orders. Its conclusion does not apply to a window that interleaves residue classes.

## Verification

[RadixRigidity.lean](RadixRigidity.lean) verifies the modular triple exclusion as `no_three` and the conclusion for every eligible node as `rigidity`. It includes the modular lifting argument. Run these commands in the `195` directory with Lean 4.33.1.

```sh
lean -o OddRadix.olean OddRadix.lean
LEAN_PATH=. lean RadixRigidity.lean
```
