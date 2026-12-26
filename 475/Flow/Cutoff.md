# A smaller size cutoff for the one-fifth theorem

The bound in Five.md can be changed to
$$
 p\ge5n,\qquad \log n\ge10^{60}.
$$
The method and all other hypotheses stay the same. We will replace the local gap bound of Section 2 of Flow.md by $10^{27}$ in place of $10^{1300}$. The point of the refinement is to use similar queue behavior at small queue lengths while bounding the probability of a prefix by deletion of a pending label.

## 1. The procedure on one gap

Assume the gap hypotheses in Section 2 of Flow.md, so $g=10^{18}$ or $2\cdot10^{18}$. Keep both half runs, the same tests on T and $T+a$, and the rule that the queue must finish empty. Change the cutoff on unfinished excursions to $w=10^6$ arrivals. Stop as soon as an excursion has lasted w arrivals without returning to zero. Keep the notation of that note for the first pending label a and arriving label x.

Set $\alpha=0.246$, $\delta=2\alpha=0.492$. At positive queue length d put
$$
 \rho_d=d/100\quad (1\le d\le10),\qquad
 \rho_d=1\quad(d\ge11).
$$
When $T+x$ is forbidden insert x into the queue without serving anything. If $T+x$ is legal and either there is no pending label or $T+x+a$ is also legal, serve x followed by a when present. In the remaining case $T+x$ is legal but $T+x+a$ is forbidden. With probability $\rho_d$ queue x and serve nothing. Otherwise serve x alone, keeping a pending. Call this last outcome a stall.

At an insertion into a nonempty queue choose the new position among $2,\ldots,d+1$ by fixed positive position weights normalized over this list. In particular the first label stays first. Prescribe the probability $p_d$ of appending at the very end by
$$
 p_1=1,\qquad p_d=3/4\ (2\le d\le10),\qquad
 p_{11}=0.9999,\qquad
 p_d=\frac{2}{(d-10)(d-9)}\ (d\ge12).
$$
This can be done by giving position two weight one and position $d+1$ weight $p_d/(1-p_d)$ times the sum of the previous weights for $d\ge2$. At an empty queue the sole insertion is forced, $p_0=1$. All new decisions use fresh randomness.

## 2. Initial probability estimates

At either test before any arrival the fraction of the remaining labels that cause the tested successor to be forbidden is at most $\alpha$, using
$$
 0.2455(1+4w/g)<\alpha .
$$
At positive length d the chance of a rise is at most $\alpha(1+\rho_d)$ and that of a descent at least $1-2\alpha$. At zero the chance of a rise is at most $\alpha$.

Compare with the walk using these upper rise probabilities and lower descent probability, staying still otherwise. At zero it stays unless it rises. This walk dominates by the common-uniform comparison of Flow.md. The rise probabilities are nondecreasing, and at positive lengths their sum with the descent probability is at most one. Start the walk in stationarity. Put $a_*=\alpha/(1-2\alpha)$. The stationary weights, normalized to start at $z_0=1$, satisfy
$$
 z_1=a_*,\qquad z_{d+1}=a_*(1+\rho_d)z_d\quad(d\ge1).
$$
These relations balance the flows between consecutive states. By direct substitution
$$
 \sum_{d=0}^{10}z_d+\frac{z_{11}}{1-2a_*}<1.975.
$$
Thus each run has probability less than $0.494$ of reaching its end with nonempty queue.

An excursion lasting w arrivals without returning to zero needs at least $w/2$ arrivals at which one of the two tested successors was forbidden. Indeed each other arrival at a positive length caused a descent and each potentially blocked arrival raised the queue by at most one. The conditional probability of a potentially blocked arrival is at most $\delta$. The exponential moment at base $(1-\delta)/\delta$ is at most $[2(1-\delta)]^w$ for the count in a prescribed window, by successive conditioning and treating unperformed tests as clear. Thus per direction the chance of a long excursion is at most
$$
 g(2\sqrt{\delta(1-\delta)})^w
 \le g\exp(-0.000128w)<10^{-6}.
$$

## 3. History comparison

Consider the event of reaching a specified served set T of size t with q pending labels after $r=t+q$ arrivals without having stopped. A history records all arrivals and choices, including the stalls. Suppose $q>0$ and delete x, the last pending label at the end of the history. This x was last from its insertion onwards, since a label behind it cannot be served before it.

While another label was ahead of x all later tests and decisions are preserved by deletion. When x was alone before a later arrival, only a stall was possible. An insertion would have put someone behind x and a double service would have removed x. That stall becomes an ordinary single service from empty in the shorter history, so the same labels are served. The test on the served set still passes and the test on the first pending label is no longer needed. Deletion cannot lengthen an excursion. It follows that the shortened history is valid and ends with T served and $q-1$ pending.

Fix such a shorter history. In every valid reinsertion, x was inserted within the last w arrivals of the longer history. At a possible slot after k arrivals of the shorter one, with length d pending, its served count is $k-d\ge r-2w$. The two tests therefore allow at most $2\cdot0.2455(g-r+2w)$ choices for x causing an insertion, even counting choices where insertion occurs only with a coin toss. The probability ratio for the specified arrival string is $1/(g-r+1)$. Consequently the summed ratio from the x choices and the string is at most $\delta$, by the inequality in Section 2 and $g-r+1\ge g/2$. We upper bound an optional decision to insert x by probability one.

It remains to sum position and subsequent-decision factors over possible slots. Track the cumulative sum Z through the steps of the shorter history. Each slot with current length d contributes $p_d$ to Z upon reaching that slot. Thus begin with $Z=p_0=1$. As another arrival is processed multiply the earlier contributions by the appropriate factor below, then add the new slot contribution.

* On a rise from zero the earlier contributions vanish because x would have been alone before the insertion. The new value is one.
* On a rise from $d\ge1$ the factor is at most $(1-p_{d+1})\rho_{d+1}/\rho_d$. In the longer history the existing insertion must be made before x. Its old position weight changes by the factor $1-p_{d+1}$ because of the extra available position. The ratio of insertion decision probabilities is either one or $\rho_{d+1}/\rho_d$.
* On a descent the factor is one. On a stall at length d it is $(1-\rho_{d+1})/(1-\rho_d)$, since the same first pending label is tested. Such a stall in the shorter history requires $d\le10$.
* On staying at zero the factor is at most $1-\rho_1$, because a still-pending x in the longer history requires a stall.

Omitting restrictions on which slots are valid can only increase the sum with these nonnegative bounds. The following invariant holds at length d:
$$
 Z\le A_d,\qquad A_d=120-d\quad(0\le d\le10),\qquad
 A_d=2+2/(d-10)\quad(d\ge11).
$$
For a rise from d between one and nine the multiplier is at most $1/2$. On a rise from ten it is $0.001$. For the larger rises use $(1-p_{d+1})A_d+p_{d+1}=A_{d+1}$ for $d\ge11$. All descents satisfy $A_d+p_{d-1}\le A_{d-1}$. At a stall or a stay at zero the multiplier is at most $1-1/(100-d)$, so even a new contribution of one fits. This proves the invariant.

## 4. Visit probability and conditioning

Put $B_0=1$ and $B_q=\prod_{d=0}^{q-1}\delta A_d$ for $q>0$. Summing over the unique deletions above gives
$$
 \Pr(T,q)\le\frac{B_q}{\binom gt},\qquad
 \Pr(T,q,\text{prescribed first pending label})\le
 \frac{B_q}{\delta(g-t)\binom gt}\quad(q\ge1).
$$
For the first inequality the case $q=0$ follows from the uniform input. For the second, when $q=1$ only the specified label may be reinserted, giving $1/(g-t)$ instead of $\delta$. Deleting a last pending label otherwise preserves the first. Moreover
$$
 B_*:=\sum_{q\ge0}B_q\le
 \sum_{q=0}^{10}60^q+\frac{60^{11}}{(1-2\delta)^2}<2\cdot10^{24},
$$
because $B_{11+k}=B_{11}(k+1)(2\delta)^k$.

Summing at each rank, a specified t-set has chance at most $B_*/\binom gt$ to be tested as the served set. As the served set plus its first pending label, sum the second bound over the t choices for that label, using $t/[(g-t+1)\binom g{t-1}]=1/\binom gt$. The extra ratio is at most $B_*/\delta$. Thus each direction has probability at most $B_*(1+1/\delta)g^{-100}<10^{-6}$ of failing a bad-set test.

A specified t-set can also be visited as the intermediate vertex in a double service. For each of its t choices of the arriving label apply the first state estimate at the preceding $(t-1)$-set and bound the conditional probability of this arrival by $2/g$. These visits add at most $2B_*/\binom gt$. Visits at the end of an arrival already have the first bound. Both runs complete with empty queues with probability greater than $1-2(0.494+2\cdot10^{-6})>0.01$. Condition on this event as in Section 2 of Flow.md. The resulting individual ratio is at most $300B_*<10^{27}$.

## 5. Substitution in the main argument

Keep all constants in Five.md and in Section 3 of Flow.md except for the new lower bound $u\ge10^{60}$ and the improved gap ratio $10^{27}$. Thus the individual ratio on a gap interior after conditioning is at most $K^2\cdot10^{27}/(1-10^{-6})<10^{28}$. Its total contribution over at most $2d(10^{27}+1)$ gap interior ranks is less than $10^{74}$. Since $M\ge10^{22}u\ge10^{82}$ this still gives the same bound $1.0001KM$ on the sum of the rank costs. The coarser single-rank cap $10^{1302}$ in Five.md is still valid. Inequality (1) of Five.md holds already at $u=10^{60}$, and the other numerical comparisons in both notes remain valid there. This proves the stated cutoff.

## 6. A further change from 5 to 4.9

In fact the same size cutoff allows
$$
 \boxed{p\ge 4.9n,\qquad \log n\ge10^{60}.}
$$
In Section 3 of Five.md use $1/(4.9\cdot500000)+Z<5\cdot10^{-7}$ for external hits. In Section 4 use $F_i=4.881\beta_i$. The phase total remains greater than one by the exact lower bound
$$
 c_{245}\ge\frac{4.881}{1000\cdot1.0001}
 \sum_{i=1}^{245}
 \frac{10^6+\left\lfloor\sqrt{10^9(1000-4(i+1))}\right\rfloor}{2\cdot10^6}
 >1.00024 .
$$
This uses integer square roots to round each reciprocal $1/K_i$ down, as checked in Verify.py. In Section 5 of Five.md replace $F_i/5$ by $F_i/4.9$.

In Section 6 use $10^{-7}N$ instead of $10^{-6}N$ for both the overlap limit and the sample size before rounding down. The overlap probability per sample is then at most $(3\cdot10^{-2})^{\lceil10^{-7}N\rceil}<N^{-200}/2$. The new counting factor per witness is at most $1/(\beta_i-2\cdot10^{-7})$ and
$$
 \frac{1.0001^2(4.881\beta_i/4.9+10^{-9})}{\beta_i-2\cdot10^{-7}}
 <0.997
$$
by checking $i=1$. Using $\log 2+200\log N+0.003\le10^{-10}N$, the probability is bounded by $2\exp(-2\cdot10^{-10}Nl_0)\le2\exp(-2\cdot10^{-19}M)$. The final union bound now has $\exp(-2000u)$ in place of $\exp(-20000u)$ and is still strictly below one.
