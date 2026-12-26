# A sharper count for the upper string's singleton marks

Let $V(n)$ count increasing lists of positive integers at most $n$ with distinct nonempty consecutive sums, including the empty list. We obtain
$$
\boxed{\limsup_{n\to\infty}\frac{\log V(n)}n\le 0.152147173445,\qquad
\limsup_{n\to\infty} V(n)^{1/n}<1.164332.}
$$
This still leaves open whether the growth rate is one.

This note uses the matrix nodes, covering argument and integration in this folder's Growth.md, and the entropy argument of Sections 3–4 of distribution/Growth.md. It strengthens the terminal counting estimate in Margins.md. In the upper string a singleton can contribute five units to the count. We show that each such contribution comes with one unit of slack, sometimes in a neighboring gap. This reduces the cost of fixing an upper binary menu from eight units to six.

## 1. Terminal strings

Use the lower bin $A$ and its disjoint dilate $B=5A/4$. The terminal menus contain either one integer or two. Every assignment gives strictly increasing internal gaps in each string and avoids equality of any five-gap sum in $A$ with a four-gap sum in $B$. The internal gaps lie in the dilated bins $nA,nB$ up to polylogarithmic errors. Write $L_J=n|J|$, $n_J$ for the number of marks and $S_J$ for the number of singleton menus in string $J$. Put $\Delta_J=L_J-3n_J+2S_J$. The estimate we need is
$$
\boxed{L_A/4\le 5\Delta_A+2\Delta_B+2S_A+2S_B+o(n).} \tag{1}
$$

Use the least mark $z_i$ in each menu and its diameter $t_i$. At every internal position,
$$
c_i=z_{i+1}-2z_i+z_{i-1}\ge 1+2t_i\ge b_i,
$$
where $b_i=1$ for a singleton and $3$ for a doubleton. This follows by taking the largest middle choice and the two least neighbors. Telescoping the internal second differences yields
$\sum_{\rm internal}(c_i-b_i)\le\Delta_J+o(n)$.
In particular $\Delta_J\ge-o(n)$. A weak mark lacks the choice $z_i+1$. Each internal weak doubleton uses at least two units of excess $c_i-b_i$.

If either string has fewer than eight marks, its own $\Delta_J$ term proves (1) up to $o(n)$. Otherwise form the increasing disjoint sequences of centers
$$
a_i=z_{i+5}-z_i\quad\text{in }A,\qquad d_j=z_{j+4}-z_j\quad\text{in }B .
$$
Both lie in a common interval of length $5L_A+o(n)$. Let $H$ be the combined length of the two exterior pieces beyond the extreme $a_i$. For each gap $g=(a_i,a_{i+1})$, put
$$
T_g=\#\{\text{singletons among }i+1,\ldots,i+5\},\qquad
\Lambda_g=\sum_{v=i+1}^{i+5}(c_v-b_v).
$$
Then
$$
a_{i+1}-a_i=15+\Lambda_g-2T_g,\qquad
H+\sum_g\Lambda_g\le 5\Delta_A+o(n). \tag{2}
$$
The second estimate follows by summing the first, since each $b_v$ occurs five times except for bounded endpoint losses. For the upper string let $\sigma_r$ be the indicator that mark $r$ is a singleton. Its spacings satisfy
$$
d_{j+1}-d_j=\sum_{r=j+1}^{j+4}c_r
\ge12-2\sum_{r=j+1}^{j+4}\sigma_r\ge4. \tag{3}
$$

## 2. Keep the slack in each gap

Let $m_g$ count the $B$ centers inside $g$. Call $g$ crowded if $m_g\ge2$. In such a gap write $d_l,\ldots,d_u$ for these centers in order. The minimum left margin $d_l-a_i$ is bounded below by three minus the two weak indicators at $A$ mark $i+5$ and $B$ mark $l$. Indeed each available unit shift towards the other center forbids distance one, and two such shifts together also forbid distance two. Similarly the lower bound on the right margin $a_{i+1}-d_u$ uses $A$ mark $i+1$ and $B$ mark $u+4$. Write $E_g^-,E_g^+\ge0$ for the actual margins minus their respective lower bounds.

Let $F_g$ count singleton flags among the two indicated $A$ marks. Let $W_g$ count weak doubletons among all four indicated marks. For a crowded gap define
$$
X_g=\Lambda_g+W_g+\sigma_l+\sigma_{u+4}
       +2\sum_{r=l+1}^{l+4}\sigma_r,\qquad
R_g=X_g-3(m_g-1).
$$
The first internal $B$ spacing is at least $12-2\sum_{r=l+1}^{l+4}\sigma_r$. Each of the remaining $m_g-2$ internal spacings is at least four. Comparing their sum and the two margins with (2) gives
$$
R_g\ge E_g^-+E_g^+ + (2T_g-F_g)+(m_g-2)
\ge E_g^-+E_g^+. \tag{4}
$$
Here both possible singleton flags of $A$ lie in the window defining $T_g$. For uncrowded gaps set $X_g=0$ and still put $R_g=X_g-3(m_g-1)$. Thus a gap with one center has zero slack and an empty gap has three units of slack.

Each weak doubleton occurs at most twice as a margin flag. Apart from the bounded endpoint contributions this costs at most $\Delta_A+\Delta_B+o(n)$ in total. To finish we will prove
$$
\sum_g(X_g-R_g)\le
  \sum_g\Lambda_g+\sum_{g\ {\rm crowded}}W_g+4S_B. \tag{5}
$$

## 3. Where five units can occur

Let $\mathcal L$ and $\mathcal U$ be the index sets of first and last $B$ centers in crowded gaps. These are disjoint, and successive first indices differ by at least two. A singleton at position $r$ of $B$ contributes to $\sum X_g$ with weight
$$
w_r=2\big|\mathcal L\cap[r-4,r-1]\big|
      +\mathbf1_{r\in\mathcal L}+\mathbf1_{r-4\in\mathcal U}.
$$
Intervals of indices are inclusive. Outside the index range there are no first or last indices. There are at most two first indices in the indicated interval. If both flags occur, neither $r-4$ nor $r-1$ can be a first index, leaving at most one. Hence $w_r\le5$. Equality requires exactly one flag and forces one of the following configurations.

* If $r$ is a first index, the other two first indices are $r-4,r-2$. The gaps starting at $r-4$ and $r-2$ each contain exactly two centers. Associate this singleton to the gap $g$ starting at $t=r-2$ and specify the gap $h$ on its left ending at $t-1$.
* If $r-4$ is a last index, the two first indices are $r-3,r-1$. The gap $g$ starting at $t=r-3$ contains exactly two centers. Associate the singleton to $g$ and specify the gap $h$ on its right starting at $t+2$.

In both cases $g$ and $h$ are crowded, with consecutive $B$ centers at the facing ends. Any intervening $A$ gaps are empty. Write $q_g$ for the number of weight-five singletons associated to $g$. A gap with any such association contains exactly two centers. Its only possible associated positions are $t+2$ specifying the left gap and $t+3$ specifying the right gap. Thus $q_g\le 2$. To prove (5) it suffices to show
$$
\sum_g R_g\ge\sum_g q_g. \tag{6}
$$

## 4. Paying for every weight-five singleton

Use the local slack $R_g$ first. Call a gap deficient if $R_g<q_g$. Its two centers are $d_t,d_{t+1}$, so $R_g=X_g-3$. Each associated singleton contributes two units in the first spacing window. Therefore $X_g\ge 2q_g$ as well as $X_g\ge3$. Integrality leaves exactly two possible pairs,
$$
(q_g,X_g)=(1,3)\quad\text{or}\quad (2,4).
$$
In either case $g$ needs exactly one additional unit. It requests this unit along one of its specified sides, using just one side if both are available.

If there is an intervening empty gap, take one of its three units. Each empty gap can be used by at most the nearest nonempty gap on each side, so this never exhausts its slack. It remains to consider adjacent gaps sharing an $A$ center.

**A request to the left.** The link between $h$ and $g$ spans $d_t-d_{t-1}$. Its length equals the sum of the right margin of $h$ and the left margin of $g$. By (3) and the definition of the margin excesses,
$$
E_h^+ + E_g^-
\ge 12-2\sum_{r=t}^{t+3}\sigma_r-(6-\sigma_t). \tag{7}
$$
The lower bounds subtracted from the margins total at most $6-\sigma_t$, since mark $t$ is one of the flags of the left margin of $g$. If $h$ has two centers its first index is $t-2$, so its only possible associated singletons are at $t,t+1$. If it has more centers, $q_h=0$.

* When $(q_g,X_g)=(1,3)$, the only singleton in $[t+1,t+4]$ is $t+2$. An additional one in this window would already give $X_g\ge4$. The right side of (7) is at least $4-\sigma_t\ge3$. Since $R_g=0$, (4) gives $E_g^-=0$. Thus $E_h^+\ge3$, and $q_h\le1$ since $t+1$ is not a singleton.
* When $(q_g,X_g)=(2,4)$, both $t+2,t+3$ are singletons. These account for all four units of $X_g$, so no other position in $[t,t+5]$ is a singleton. The right side of (7) is at least two. Since $E_g^-\le R_g=1$, we obtain $E_h^+\ge1$. Neither $t$ nor $t+1$ is a singleton, hence $q_h=0$.

**A request to the right.** The spacing is now $d_{t+2}-d_{t+1}$ with window $[t+2,t+5]$. The subtracted lower bounds total at most $6-\sigma_{t+5}$. If $h$ has two centers its possible associated singletons are at $t+4,t+5$. Reflecting the six offsets by $j\mapsto5-j$ in the previous computation shows that $E_h^-\ge3$ and $q_h\le1$ in the first case, and $E_h^-\ge1$ and $q_h=0$ in the second.

**No double use.** Every adjacent recipient $h$ of a request is nondeficient. If $q_h=0$, each request uses one unit from the facing margin excess. At most one request arrives from each side, and (4) bounds their sum by $R_h$. If $q_h>0$, receipt of any request forces $q_h=1$ and $R_h\ge3$. This covers its own unit and up to two requests. The empty-gap and adjacent-gap allocations use disjoint sets of gaps. This proves (6), and hence (5).

## 5. Summing and applying the entropy argument

Let $N_{\rm out}$ be the number of $B$ centers in the two exterior pieces. By (3), $N_{\rm out}\le2+H/4$. There are $n_A-6$ interior gaps and $n_B-4$ centers in $B$. Using (5) and (2) gives
$$
\begin{aligned}
3(n_B-n_A)
&=\sum_g3(m_g-1)+3N_{\rm out}-6\\
&\le\sum_g\Lambda_g+\Delta_A+\Delta_B+4S_B+3H/4+o(n)\\
&\le6\Delta_A+\Delta_B+4S_B+o(n).
\end{aligned}
$$
Substitute $3n_J=L_J-\Delta_J+2S_J$ and $L_B=5L_A/4$ to obtain (1).

Apply Section 3 of distribution/Growth.md with $(a_A,a_B)=(5,2)$ and $(b_A,b_B)=(2,2)$. The costs of fixing binary menus are now $(k_A,k_B)=(12,6)$ since $k_J=2a_J+b_J$. The other hypotheses and the forbidden patterns are unchanged. Use $\lambda=0.108504$ and the scaled paired bins from Section 5 of this folder's Growth.md. Each bin uses (1) in place of the old terminal estimate. These savings supersede the earlier paired-bin discounts. Subtract the new discount just once.

The program refund.py checks the weight-five types and all six-position singleton configurations used in (7) and its reflection. It also checks the singleton and binary query inequalities using exact fractions. Floating point only proposes a candidate. The new paired-bin discount is
$$
\frac{184092137647}{3075000000000000}.
$$
The program subtracts it from the unrounded rational upper sum for the logarithmic rate and bounds the exponential by a Taylor sum with a remainder. The resulting upper bounds are $0.152147173445$ for the logarithmic rate and $1.164331582514$ for the base.

To reproduce the finite checks in this directory run

~~~sh
node Rank.js
python3 -B refund.py
~~~

Refund.log records the output of refund.py. The transfer check is shared with Growth.md. The finite checks are separate from the handwritten geometric and entropy arguments. This sharper result has not been verified end to end in Lean.
