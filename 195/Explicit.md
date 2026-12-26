# A uniform logarithmic saving and an executable order

The [main proof](README.md) works if we activate additional nodes early. This gives an explicit version with the following bound for the set $D$ of positive absolute differences of ordered four-term progressions.

$$\sup_{m\in\mathbb Z}|D\cap[m,m+N)|=O\left(\frac{N}{\log N}\right).$$

The construction still excludes all powers of two and all differences not divisible by $2^K$. It also retains the option of excluding any finite set of values from all four positions as in [Refinements](Refinements.md). For this particular order the logarithmic saving is sharp along a sequence of interval lengths.

## Formula for the order

Number stages from zero. At stage $j$ the current side is nonnegative for even $j$, negative for odd $j$. Let $M$ bound all previously listed magnitudes. Initialize $M=2$, or increase it to accommodate a prescribed initial interval. Take $Q$ to be the least power of two with $Q>2M$ and $Q\ge2^K$.

* Make every node of modulus $q<Q$ active. If already assigned a permanent preference it keeps it. Initially give the nonnegative side the zero child at every active node and the negative side the one child.
* On the current side, order the $Q$ residues using these binary preferences, with ranks $r=0,\ldots,Q-1$. In residue of rank $r$ list all unused points of the current side with magnitude at most
$$5M\,3^{Q-1-r}.$$
* Within each residue use the inactive rules from the two notes. With one old point in a node, favor its child. Otherwise favor the nearest point on the current side. The old point, if it exists, is unique since $q\ge Q>2M$.
* Set the new bound to $M'=5M\,3^Q$. At nodes newly active for the next stage give the side just listed the reverse of its current preference, and give the other side the opposite of that permanent preference.

All points up to $5M$ on the current side are covered. If $b$ lies in the second child at an active node, the cutoff in every residue of the first child is at least three times the cutoff $H$ in its residue. Since $H\ge M$, this includes all required values through $2|b|+M$. Thus the enlargement property in the main proof holds. An inactive node containing two points of the current block certainly becomes active at the next stage since their difference is at most $2M'$. This verifies the two construction rules used in localization. Extra early activations introduce no conflicts because an inactive node previously held at most one old point.

## Counting differences

Suppose a progression starts in this block. Then $q=2^{\nu_2(h)}\ge Q$ by localization, while
$$|h|\le |a|\le 5M\,3^{Q-1}.$$
Thus $\log |h|\le C Q$ for an absolute constant $C$. In any interval of length $N$ at most $\sqrt N$ positive gaps are below $\sqrt N$. All larger surviving gaps are divisible by a common power of two at least $(\log N)/(2C)$. There are at most $1+2CN/\log N$ such multiples in the interval. This proves the assertion. It also bounds the number of ordered progressions in $[-N,N]$ by $O(N^2/\log N)$ by counting first terms and the two signs of the gap.

## Lower bound for this order

Consider the first residue in the block and let $H=5M\,3^{Q-1}$ be its cutoff. Within that residue choose $b$ on the current side with $Q\le |b|<3Q$ in the second child modulo $2Q$. Such a choice exists since the two successive representatives in this magnitude range have opposite bits. It is unused since $Q>2M$.

For each odd $u$ with $5\le u\le H/(2Q)$ take $a$ farther out on that side by $uQ$ and continue the progression inward from $a$ through $b$. For large stages, $a$ is within the cutoff in the first child. The remaining two terms lie on the opposite side at magnitudes greater than $M$, hence are unused. They occur in the next block in the required order, since the preference there at modulus $Q$ agrees with the one just used. These give $\Omega(H/Q)=\Omega(H/\log H)$ distinct gaps below $H$. This lower bound concerns the displayed construction alone.

## Reproduction

Run `python3 Blocks.py --radius 1024 --depth 0` with Python 3.10 or newer. The program computes the induced order on the requested box, then checks every nondegenerate progression in both directions. This box is a restriction of the infinite order, not its initial segment. The program avoids building giant blocks by stopping radius calculations once the relevant comparisons are decided. When the old bound exceeds twice the box radius, every node needed to compare two points in the box is active and the next two stages cover it.

In $[-1024,1024]$ the checker examined 698,709 sets of four equally spaced points at each depth. At depth zero, 4,705 were ordered, with 78 distinct gaps. One survivor was $(32,8,-16,-40)$. Depth four gave 3,258 ordered progressions with 36 gaps. Depths eight and eleven gave none in that box. The lower bound above explains why finite tests cannot certify a solution.
