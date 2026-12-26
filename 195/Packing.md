# Why deleting a sparse set does not repair this order

The [explicit construction](Explicit.md) confines four-term progressions to very few common differences. Nevertheless, the progressions can occupy almost all values in disjoint groups of four.

**Proposition.** Fix any affine sublattice $A=r+m\mathbb Z$, $m\ge1$. Along a sequence of centered intervals $[-2H,2H)$ there are pairwise disjoint ordered four-term progressions in $A$ covering a fraction $1-o(1)$ of its points there. In particular, a restriction of this order to a four-term-free subset has lower relative symmetric density at most $3/4$ in every such $A$. Reordering a set of density zero while preserving all other comparisons cannot suffice.

## Choosing many independent binary digits

Work at a large nonnegative-side stage with previous magnitude bound $M$ and active cutoff $Q$ as in the explicit construction. Then $2M<Q\le4M$ eventually. Write $m=2^s u$ with $u$ odd. Choose

$$k=w=\lfloor\sqrt{\log_2 M}\rfloor,\quad v_0=\lceil 2\log_2 M\rceil,\quad v_i=v_0+iw\ (0\le i<k),$$
$$P=2^{v_0+kw},\qquad H=mP^2.$$

The residue of $b\in A\cap[0,H)$ modulo $P$ is uniform among residues compatible with $A$ since $\operatorname{lcm}(m,P)$ divides $H$. Hence the $k$ disjoint $w$-bit digits starting at bits $v_i$ are independent and uniform once $v_0>s$. Call their low bits the mask of $b$.

For all but an $o(1)$ fraction of masks choose a set bit $i$ such that clearing it gives an injective map on the selected masks. To see this, partition the Boolean lattice into symmetric inclusion chains and send every nonbottom member to its predecessor. Such a partition follows by induction. Given a chain of sets $S_l,\ldots,S_{k-l}$ of the indicated sizes, append $S_{k-l}$ with the new element adjoined, and use all the other augmented sets as the second chain if nonempty. Each chain meets the middle level once. Thus the excluded fraction is $\binom{k}{\lfloor k/2\rfloor}/2^k=o(1)$.

## Constructing disjoint progressions

For a selected $b$ set $q=2^{v_i}$, $\delta=uq$ and $h=H+\delta$. Consider
$$(a,b,c,d)=(b+h,\ b,\ b-h,\ b-2h).$$
All entries belong to $A$ since $m$ divides $h$. Make the following exclusions.

* Remove $b$ within $2uP$ of an endpoint of $[0,H)$, a fraction $O_m(P/H)$. Thus $a,b,c,d$ lie respectively in $[H,2H),[0,H),[-H,0),[-2H,-H)$.
* Remove $b$ congruent to an old value modulo $2^{v_0}$. This costs $O_m(M/2^{v_0})$ since there are at most $2M+1$ old values.
* Require the selected digit to admit addition of $u$ and subtraction of $u$ or $2u$ without a carry or borrow outside the digit. The loss is $O_m(2^{-w})$, since selecting a digit used only the low bits.
* Discard residues of $b$ modulo $Q$ whose positive cutoff is below $2H$. There are only $O(\log H)$ such residues by the geometric cutoff formula. This costs $O_m((\log H)/Q)=o(1)$ since $H$ grows polynomially in $M$. The point $a$ has the same residue modulo $Q$.

Thus all but $o(H/m)$ choices remain. Their separating modulus is $q$ because $u$ is odd and $H$ is divisible by $2q$. The class of $b$ modulo $q$ is empty before this stage. The selected bit of $b$ is one and that of $a$ is zero. Both points occur in this block, with $a$ before $b$ by the nearest-representative rule. The opposite block covers $c,d$, since the current block reaches beyond $H$. Its newly assigned preference is the same as that of the current block at this node, so $c$ precedes $d$.

Finally $a,c$ have the predecessor mask of $b$, and $d$ has the original mask. The term $H$ is zero modulo $P$, and the no-carry condition protects every unselected digit. Each of the three images determines the original mask, hence $i$ and $h$, so each map from $b$ is injective. The four ranges are disjoint. We have produced $(1-o(1))H/m$ disjoint progressions, proving the proposition.

This obstruction concerns this enumeration. It imposes no density ceiling on unrelated constructions.
