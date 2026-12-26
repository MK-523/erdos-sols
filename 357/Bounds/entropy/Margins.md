# A smaller cost for singleton choices

The purpose of this note is to sharpen the last discount in Growth.md. We keep the same verified matrix nodes and $\lambda=0.108504$. The revised result is
$$
 \limsup\frac{\log V(n)}n\le0.152157663892,\qquad
 \limsup V(n)^{1/n}<1.164344.
$$
This still leaves the question of growth rate one open. Read this with Sections 2–4 of the older file distribution/Growth.md.

## Terminal choices

Use the same lower interval $A$, upper interval $B=5A/4$, and notation as in distribution/Growth.md. The terminal sets of choices have size one or two. Every assignment has increasing internal gaps and avoids equality of a five-gap sum in $A$ and a four-gap sum in $B$. If $S_J$ is the number of singleton menus, $n_J$ the number of marks, $L_J$ the bin width in the original scale, put $\Delta_J=L_J-3n_J+2S_J$. We obtain
$$
 L_A/4\le 5\Delta_A+2\Delta_B+2S_A+4S_B+o(n).                \tag{1}
$$
Recall that $z_i$ is the least allowed mark and $c_i=z_{i+1}-2z_i+z_{i-1}$. Writing $b_i=1$ for a singleton and $3$ for a doubleton, strict convexity for every assignment gives $c_i\ge b_i$. The internal excess $\sum(c_i-b_i)$ is at most $\Delta_J+o(n)$ by telescoping. A mark is weak if $z_i+1$ is unavailable. Each weak doubleton costs at least two units of excess.

Order the centers $a_i=z_{i+5}-z_i$ from $A$ and $d_l=z_{l+4}-z_l$ from $B$ inside the common interval of length $5L_A+o(n)$. Both sequences are strictly increasing, and disjoint from one another. For a gap from $a_i$ to $a_{i+1}$ put
$$
 T_i=\#\{\text{singletons among }i+1,\ldots,i+5\},\qquad
 \Lambda_i=\sum_{v=i+1}^{i+5}(c_v-b_v).
$$
Its exact width is $15+\Lambda_i-2T_i$. Let $H$ be the total outside length before the first and after the last $A$ center. As in the previous proof, $H+\sum_i\Lambda_i\le5\Delta_A+o(n)$ since each internal $b_v$ appears five times except for bounded endpoint losses. If either string has fewer than eight marks its own $\Delta$ term suffices for (1).

Suppose $m\ge2$ centers $d_l,\ldots,d_u$ are inside the gap. The two margins sum to at least $6-F_i-G_i$ by the available unit shifts at their endpoints, as in the earlier proof. Here $F_i$ counts singleton flags among the two $A$ marks $i+1,i+5$, and $G_i$ counts weak doubletons among those marks and all weak flags among the two $B$ marks $l,u+4$. The two $A$ marks are in the window defining $T_i$, so $F_i\le2T_i$.

The nominal spacing in $B$ is 12. Each spacing deficit $[12-(d_{j+1}-d_j)]_+$ is at most twice the number of singleton marks in $j+1,\ldots,j+4$, hence at most eight. Keep just the deficit $D_i$ for the first edge $(l,l+1)$ in each crowded gap. Thus
$$
 6+12(m-1)-F_i-G_i-D_i-8(m-2)\le 15+\Lambda_i-2T_i,
 \qquad
 3(m-1)\le\Lambda_i+G_i+D_i.
$$
Use zero flags and zero deficit for gaps with at most one center. The second inequality then holds there as well.

The retained edges are vertex-disjoint as pairs of $B$ centers. Each singleton lies in at most two of their four-mark spacing windows. Indeed, their starting indices are at least two apart, and only four consecutive starting indices can use a given mark. Each weak doubleton contributes to flags at most twice per string, as does each singleton of $B$. Thus $\sum G_i\le\Delta_A+\Delta_B+2S_B+o(n)$.

The outside pieces contain at most $2+(H+D_{\rm out})/12$ centers, where $D_{\rm out}$ sums deficits of edges internal to these pieces. After multiplication by three, their deficit cost is only $D_{\rm out}/4$. A singleton charged on outside edges alone therefore costs at most two. Only $O(1)$ singleton indices near the two boundaries can be charged both outside and inside, since the windows have length four. Consequently
$$
 \sum D_i+D_{\rm out}/4\le4S_B+O(1).
$$
Adding the gap and outside bounds gives $3(n_B-n_A)\le6\Delta_A+\Delta_B+6S_B+o(n)$. Substitute $3n_J=L_J-\Delta_J+2S_J$ and use $L_B=5L_A/4$ to obtain (1).

## Entropy calculation and verification

In the decision tree of Section 3 of distribution/Growth.md retain $(a_A,a_B)=(5,2)$ and replace $(b_A,b_B)$ by $(2,4)$ in view of (1). The costs $k_J=2a_J+b_J$ are now $(12,8)$. These are the only changes to the entropy argument. We keep the finer interval choices, node table, slope price, and lower bound for $\log 2$ used in the new Growth.md.

The program margins.py checks the revised singleton inequalities and every binary decision inequality using exact rational arithmetic. The new discount is $759170070923/15375000000000000$. It is subtracted from the logarithmic upper sum before rounding. The program then bounds the exponential by a Taylor sum and a rigorous remainder. It relies on the transfer nodes verified separately by Rank.js. Run the folder's replay.sh to check both. The three arithmetic lemmas in Margins.lean check the local crowded-gap inequality, the overlap test and the final substitution. They do not verify the entire counting proof.

