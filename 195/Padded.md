# When triple avoidance forces all binary comparisons in a shorter window

Suppose $t$ is an injective rank and the integer interval $[l,r]$ has no ordered three-term arithmetic progression of either sign. Equivalently, in every three equally spaced positions the middle rank is a strict extremum.

**Odd comparison lemma.** If $h$ is positive and odd and $[x,x+2h]\subseteq[l,r]$, then
$$t(x)<t(x+h)\quad\Longleftrightarrow\quad t(x)<t(x+1).$$

Adjacent comparisons alternate, and the same holds along each chain of spacing two. Induct on $h$, the case $h=1$ being immediate. Set $m=x+h$ and $z=x+2h$. By induction the comparison between $x+2$ and $m$ agrees with the unit comparison starting at $x+2$, hence with the one at $x$. The two outer endpoints $x,z$ are both on the same side of the rank of $m$, and so are the two inner endpoints $x+2,z-2$. If the claim fails, both outer ranks are above both inner ranks, or both are below. But the comparisons from $x$ to $x+2$ and from $z-2$ to $z$ must agree. They are $h-1$ steps apart along the chain of spacing two. This is a contradiction.

Consequently if $2m-l\le r$, then in $[l,m]$ one parity precedes the other. The same argument after restricting to even and odd indices gives the binary comparisons wherever the required padding remains available.

## Consequence for decreasing four-term progressions

Suppose the following intervals occur in order, with arbitrary internal orders and possibly with other values interspersed.
$$
[0,n-1],\qquad [-6n+6,-1],\qquad [n,7n-7].
$$
Suppose the latter two intervals each contain no ordered three-term progression. Assume the full enumeration has no increasing four-term progression.

Then **all** the [gap conclusions](GapSpectrum.md) and the [lower bound $n^2/12-O(n\log n)$ on the number of decreasing occurrences](Seeds.md#why-so-many-progressions-survive) hold. There is no binary-order hypothesis on any of the windows.

Indeed, for $n\ge5$ the odd comparison lemma gives a parity split on $[-2n,-1]$ by reflection, and another on $[n,3n]$. Upon restricting to the child $z\mapsto2z+i$ with $i=0$ or $1$, the new size is $\lfloor(n+1-i)/2\rfloor$. All three padded intervals for this new size map into the corresponding old ones. This gives the same split at every required descendant.

[Padded.lean](Padded.lean) proves the odd comparison lemma, parity separation and inheritance of the hypotheses down the entire tree. Its theorem `Padded.tower` supplies the input to `spectrum`, `thrice` and `pairs` in [GapSpectrum.lean](GapSpectrum.lean) and [GapPairs.lean](GapPairs.lean). The summation converting forced pairs to an asymptotic count is written separately.
