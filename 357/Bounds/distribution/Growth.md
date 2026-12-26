# Counting valid lists using two block lengths

**Partial result for arbitrary lists.** For a strictly increasing list of positive integers at most $N$, call the sums over nonempty consecutive blocks its block sums. Write $V(N)$ for the number of such lists with distinct block sums, including the empty list. We obtain the computer-assisted upper bound

$$
\limsup_{N\to\infty} V(N)^{1/N}<1.165561.
$$

This proof uses the menu cover and transfer inequalities included in this archive. It adds a constraint using five-term sums in one interval and four-term sums in another. The constraint applies to every family of valid assignments.

## 1. The estimates used

Use natural logarithms. Put $w(m)=2m-1$, $r=0.23105$, $\mu=0.085$, $\lambda=0.11070$. The following facts are proved in the accompanying notes.

* Fix a partition of $(0,1]$ into finitely many intervals and record the counts of terms in their dilates by $N$. For each fixed positive lower bound on $k/N$, up to a subexponential choice of tuples, every retained prefix mark $S_i$ belongs to a menu of $m_i$ possible integers of polylogarithmic diameter. In each bin we keep a consecutive, even-length string of marks, trimming $O(\rho N+1)$ positions at each end. A very short bin may be discarded altogether. If $W_J$ denotes the sum of $w(m_i)$ over the retained string for bin $J$ and $x_J$ is its upper endpoint, then $\sum_J W_J/x_J\le N+o(N)$. See the section on covering prefix choices in Previous.md and the proof in old/TwoEndpoints.md. The same proof allows unequal fixed widths. In the packing step one uses the upper endpoint of each bin to bound its internal gaps.
* For the logarithm of the number of choices of an individual string, the estimate $\alpha W_J+u L_J+o(N)$ holds at the nodes $(u,\alpha)$ in Integral.py, where $L_J=N|J|$. The internal gaps are in the dilated bin and are strictly increasing. Thus their total variation is at most $L_J$, replacing $N/R$ in the uniform-bin argument. The node $(0,r)$ is elementary. The two estimates at $u=0.085$ and $0.28$ are proved in Previous.md with check2.js. The intervening nodes use old/Transfer.md with Price.py. One may interpolate any two valid logarithmic estimates.
* In Price.py the last matrix test is strengthened. If the fourth-power test fails, an integer vector $w>0$ with $M^{\mathsf T}M w\le\lfloor\sqrt{\mathrm{bound}}\rfloor w$ also suffices. Indeed the largest row sum after conjugation by the positive diagonal matrix with diagonal $w$ bounds the spectral radius. The matrix $M$ uses entrywise upper bounds scaled by the integer $P$ of the checker. The target is rounded down. The vector is found by iteration and checked explicitly, so no convergence assumption is needed. All earlier finite reductions remain unchanged.

Use $\alpha(x)=\min(r,\lambda/x)$ and let $u(x)$ be its interpolated partner. With no further tests the limiting logarithmic rate is at most
$$
s=\lambda+\int_0^1 u(x)\,dx.
$$
The proof is the integration argument of Previous.md. Integral.py bounds $s$ above by $0.153237768408$ by rational arithmetic. We next subtract an explicit positive quantity.

## 2. A packing inequality for two strings

Take an interval $A\subset(0.48,0.60]$ and its dilate $B=5A/4$. Thus $L_B=5L_A/4$. Write $J$ for either bin. Suppose every mark in each retained string now has one or two allowed values. Assume that **all** assignments satisfy strict convexity within each string and avoid equality of any five-gap sum in $A$ with a four-gap sum in $B$. Each internal gap is in $NJ$ up to a polylogarithmic error, by comparison with a fixed realization of the original tuple. Let $n_J$ be the number of marks and $S_J$ the number of singleton menus. Set
$$
W'_J=3n_J-2S_J,\qquad \Delta_J=L_J-W'_J .
$$
We prove
$$
\Delta_J\ge-o(N),\qquad
L_A/4\le 5\Delta_A+2\Delta_B+4S_A+8S_B+o(N). \tag{1}
$$

Work within a string. Let $z_i$ be the least allowed mark, $t_i$ the diameter, $g_i=z_i-z_{i-1}$, $c_i=g_{i+1}-g_i$, and $b_i=1$ for a singleton and $3$ for a doubleton. Using the largest middle choice and the two least neighboring choices gives $c_i\ge 1+2t_i\ge b_i$ at every internal mark. Hence $\sum_{\rm internal}(c_i-b_i)\le\Delta_J+o(N)$ by telescoping. Call a mark weak if $z_i+1$ is unavailable. Each weak internal doubleton costs at least two units of excess. The number of weak marks is at most $S_J+\Delta_J/2+o(N)$.

Let $a_i=z_{i+5}-z_i$ in $A$, and $d_j=z_{j+4}-z_j$ in $B$. Both sequences lie in the same interval of length $5L_A+o(N)$ and are strictly increasing. If either string has fewer than eight marks, its $\Delta_J$ alone proves (1) up to $o(N)$. Otherwise write $\ell_i=a_{i+1}-a_i$ and $\Lambda_i=\sum_{v=i+1}^{i+5}(c_v-b_v)$. Then $\ell_i\le15+\Lambda_i$. For the total outside length $H$ beyond the extreme $a_i$ in the common interval,
$$
H+\sum_i \Lambda_i\le 5\Delta_A+o(N),\qquad
\sum_j [12-(d_{j+1}-d_j)]_+\le 8 S_B .
$$
The first inequality follows by subtracting the contributions of $b_v$, each counted five times except for bounded endpoint losses. For the second, each singleton can reduce a step sum by at most two and occurs at most four times.

Consider a gap $(a_i,a_{i+1})$ containing $m\ge2$ centers $d_j$, from $d_l$ to $d_u$. The left margin is at least three minus the number of weak marks among $i+5$ of $A$ and $l$ of $B$. Indeed if neither is weak, we may increase $a_i$ by one, decrease $d_l$ by one, or do both independently. Equality must remain impossible. If both are weak the margin is still at least one. At the right end use marks $i+1$ of $A$ and $u+4$ of $B$. Let $F_i$ be the four weak indicators summed and $D_i$ the total internal spacing deficit in this gap. Then
$$
15+\Lambda_i\ge 6-F_i+12(m-1)-D_i,
\qquad 3(m-1)\le\Lambda_i+F_i+D_i,
$$
where the last inequality uses $m\ge2$. For zero or one center the last inequality holds without any deficit or flags. Each weak mark contributes at most twice. The two outer pieces contain at most $2+(H+D_{\rm out})/12$ centers, using only the spacing deficits internal to those pieces. Adding all bounds gives
$$
3(n_B-n_A)\le 5\Delta_A+2S_A+\Delta_A+2S_B+\Delta_B+8S_B+o(N).
$$
Substituting $3n_J=L_J-\Delta_J+2S_J$ proves (1).

## 3. From an arbitrary distribution to the packing inequality

Now restore all original menus and let $Y=(Y_A,Y_B)$ have any distribution supported on valid fillings. Use Shannon entropy $H$ in nats. Define
$$
p_J=\frac{\lambda/x_J-r+\mu}{\mu},\quad
d_J=(1-p_J)\mu,\quad
D=\sum_J p_J(rW_J-H(Y_J))+I(Y_A;Y_B).
$$
Here $0<p_J<1$, and $I(Y_A;Y_B)=H(Y_A)+H(Y_B)-H(Y)$ is mutual information. The transfer estimate at $\mu$ gives
$$
H(Y)\le\sum_J \big[(\lambda/x_J)W_J+d_J L_J\big]-D+o(N).
\tag{2}
$$
In fact subtracting $H(Y)$ from the sum before the $-D$ leaves $D$ plus the sum over $J$ of $(1-p_J)[(r-\mu)W_J+\mu L_J-H(Y_J)]$, each bounded below by $-o(N)$.

Take constants $0<P_J\le p_J$ and $c\ge0$ with $5c\le d_A$, $2c\le d_B$. In (2) we can extract an additional amount from the last two nonnegative transfer remainders if $L_J>W_J$. Since $H(Y_J)\le rW_J$, those remainders are at least $d_J(L_J-W_J)$. Thus in place of subtracting just $D$ in (2), we may subtract
$$
D_P+c[5(L_A-W_A)+2(L_B-W_B)],\qquad
D_P=\sum_J P_J(rW_J-H(Y_J))+I(Y_A;Y_B).
\tag{3}
$$
This uses the nonnegativity of $rW_J-H(Y_J)$ as well.

We show under explicit numerical tests that (3) is at least $c L_A/4-o(N)$. At each node of a finite decision tree let $M_J$ denote the sum of the logarithms of the current menu sizes. Use the potential
$$
\Phi=\sum_J P_J M_J+\sum_J(1-P_J)H(Y_J)-H(Y)\ge0.
$$
All entropies now refer to the conditional distribution at that node. Initially $D_P=\Phi+\sum_J P_J(rW_J-M_J)$. For a query $U$ generated using only one string $Y_J$ and independent auxiliary randomness, followed by restriction of the corresponding menu, the decrease of $\Phi$ in conditional expectation is at least
$$
P_J\big(M_J-\mathbb E M'_J-I(Y_J;U)\big).
\tag{4}
$$
Indeed the joint information about $U$ equals $I(Y_J;U)$, and the contribution from the other string is nonnegative.

First reduce each menu of size $m>2$ to two values by choosing uniformly a two-element subset containing the true value. Its information is at most $\log\binom m2-\log(m-1)=\log(m/2)$, so (4) is nonnegative. Write $(a_A,a_B)=(5,2)$, $(b_A,b_B)=(4,8)$, and $k_J=2a_J+b_J$, so $(k_A,k_B)=(14,12)$. Require
$$
2a_J c\le0.0565P_J,\qquad b_Jc\le rP_J. \tag{5}
$$
The initial term $P_J(rw(m)-\log m)$ then pays $c a_J$ per unit removed from $W_J$ in this reduction and $c b_J$ for each original singleton. In fact $rw(m)-\log m\ge 0.0565(m-2)$ for $m\ge3$ by checking $m=3$ and bounding each further logarithmic increment by $\log(4/3)$. At $m=2$ the term is nonnegative.

While some assignment violates one of the local constraints in Section 2, choose a particular forbidden pattern on its at most four marks. A triple within one string uses three slots. A forbidden equality uses two slots of $B$ followed by two of $A$, in that order. Query the values until the first disagreement with the forbidden pattern and fix the queried genuine binary menus. Previously fixed positions are skipped. Every pattern contains at least one genuine binary slot since the true assignment is valid. Each round fixes at least one more menu, so the procedure terminates.

Fixing a binary menu costs $c k_J$, accounting for two units removed from $W_J$ and one new singleton. If the conditional probability of matching a slot is $v$, formula (4) pays at least $P_J(\log2-h(v))$ with $h$ the binary entropy. At the last slot a match is impossible, so the surplus after its cost is at least $0.69P_J-k_Jc$. For earlier slots, given a lower bound $f\ge0$ on the next surplus, put $t=\min(f,2P_J)$. A valid lower bound for the current surplus is
$$
t/2-t^2/(8P_J)-k_Jc .
\tag{6}
$$
Indeed minimizing $P_J(\log2-h(v))+v t$ over $0\le v\le1$ gives $t/2-P_J\log\cosh(t/(2P_J))$. Use $\log\cosh u\le u^2/2$, obtained by integration of $\tanh u\le u$ for $u\ge0$. If a matching branch has zero probability the bound remains valid. Check that each backward step including the last slot is nonnegative for the three types of patterns and their nonempty subsequences. This proves that each round pays for all fixed menus in conditional expectation.

The final menus obey Section 2 for every assignment. Telescoping (4) and using $\Phi\ge0$ at each leaf gives
$$
D_P\ge c\,\mathbb E\sum_{J=A,B}\left[a_J(W_J-W'_J)+b_JS_J\right].
$$
Adding the second term in (3) and invoking (1) proves the claimed saving. The terminal choice sets need not themselves cover all original fillings. The conditional averages throughout are what transfer the estimate to the entire distribution.

## 4. Summation and reproducibility

For $j=4800,\ldots,5999$ take $a=j/10000,\ b=(j+1)/10000$. Partition $(a,b]$ into fine bins $A$, pairing each with $B=5A/4$. All pairs are disjoint. On this coarse interval use
$$
P_A=(\lambda/b-r+\mu)/\mu,\qquad
P_B=(4\lambda/(5b)-r+\mu)/\mu,
$$
and take $c$ as in Cross.py. The script checks (5), every backward step (6), and
$$
5c\le r-\lambda/a,\qquad 2c\le r-4\lambda/(5a).
$$
These last two tests give the needed bounds on $c$ from the smallest possible $d_J$.

Given one tuple, use a uniform distribution over its valid lists of the specified bin counts. By subadditivity, bound entropy separately for each pair of strings, for the remaining single strings using the interpolated transfer bounds, and for the excluded terms. The retained marks and excluded terms determine the list, and the excluded terms form an increasing subsequence. With $b_0$ excluded there are at most $\binom N{b_0}$ choices. As in Previous.md take $N$ large first and then let $\rho$ decrease, for a fixed partition. Lengths with $k/N\to0$ contribute $\exp(o(N))$ by the binomial bound. The menus, bin counts and lengths have subexponential overhead. Refine all bins, preserving the pairing. The price integral is unchanged and the savings sum exactly, since the total width in each lower interval is $b-a$. This proves
$$
\limsup N^{-1}\log V(N)
 \le s-\sum_{j=4800}^{5999}c_j(b-a)/4.
$$

Run check2.js with Node.js, then run Cross.py with Python 3.9 or later, with assertions enabled. The latter imports Integral.py and Price.py. All certificate comparisons are exact, including the last test on the exponential. The search in Cross.py is only a way to find candidates. Its concluding tests recheck every selected value. This part of the work has not been formalized in Lean.

