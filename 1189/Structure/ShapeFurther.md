# A prime-power recurrence for the height profiles

Let $I_x(k)$ count the irreducible sets of $k$ distinct moduli $>1$ whose largest member is at most $x$. Irreducibility concerns the moduli themselves. No proper subset can cover the integers, even with a different assignment of residues. Write $B_k=3\cdot 2^{k-3}$ for $k\ge 5$.

The following finite recurrence produces a family $H_x$ of sets. The theorem **frontier_spec** identifies it with the full antichain of irreducible sets of height at most $x$. Thus for $k\ge5$,
$$
 I_x(k)=[z^k]\sum_{e\in H_x}z^{|e|},\qquad
 I(k)=I_{B_k}(k),\qquad
 m(k)=\sum_{x=0}^{B_k-1}\mathbf1_{I_x(k)=0}.
$$
The Lean statements **layer_eq**, **tally_spec** and **height_sum** use cardinalities directly. The executable version **minimum** bisects using nonempty layers. It first tests $4k$ as an upper bound and falls back to $B_k$ if needed. The theorem **minimum_spec** includes the nonexistence of a minimum for $k<5$.

## Recurrence

For $x\ge12$ take the pool $P$ of $2\le d\le x$ satisfying $p^j(p+1)\le x$ for every prime power $p^j\mid d$ with $j\ge1$. For smaller $x$ take the full interval. This uses the earlier arithmetic pool theorem.

The state is a hypergraph $F$ of subsets of $P$, together with current widths $w_d$. Start with all singleton edges and $w_d=d$. For a family $G$, write $\min_\subseteq G$ for the family obtained by discarding every proper superset of another member.

Process the prime powers $r=p^{a+1}\le x$ in descending order. At each step let $D$ be the labels occurring in some current edge with $r\mid w_d$, and put $E=\{e\in F:e\cap D=\varnothing\}$. Divide every width divisible by $r$ by $p$.

* If $|D|<p$, continue with $E$.
* Otherwise take **each unordered partition** $\mathcal P$ of $D$ into $p$ nonempty parts. For each $C\in\mathcal P$ put $F_C=\{e\in F:\varnothing\ne e\cap D\subseteq C\}$. Continue with
$$
 G_{\mathcal P}=\min_\subseteq\left(E\ \cup\
 \left\{\bigcup_{C\in\mathcal P}e_C:\ e_C\in F_C\ \text{for every }C\right\}\right).
$$

Process the children separately through all remaining digits. Return the inclusion-minimal edges in the union of the returned families. Merging the alternatives before finishing their remaining digits would allow incompatible choices to mix. The terminal state returns its current family. The final inclusion-minimal family is $H_x$.

Theorems **branch_bound** and **deterministic** give a single child for $|D|\le p$ and at most $\binom{p+t}p p^t$ children for $|D|=p+t$, by choosing one anchor per part and assigning the remaining labels to anchors. This bound applies to one transition. State sizes and total running time can still be very large. The formula is structural and recursive, with no efficiency or elementary closed-form claim.

## Correctness

Fix any $S\subseteq P$ as a test set. The proof interprets a profile as realizable if one assignment $b_d$ makes every integer $z$ hit some whole edge $e\subseteq S$, meaning $z\equiv b_d\bmod w_d$ for every $d\in e$. This interpretation is only used for correctness. The recurrence constructs the output for all $S$ simultaneously.

At a step $r=p^{a+1}$ there is no higher power of $p$ in any current width. A hit on an active label is equivalent to a hit modulo the reduced width together with agreement in the base-$p$ digit at position $a$. Every reduced-width residue pattern coming from $z$ can be lifted to every value of this digit. Indeed let $L$ be the lcm of $p^a$ and the reduced widths. The integers $z+iL$ for $0\le i<p$ keep the reduced residues fixed and realize all digit values, since $L$ has exact $p$-adic valuation $a$.

Given a witness, separate active labels by the digit of $b_d$. A lift with a prescribed digit can only hit an inactive edge or an edge whose active labels lie in that digit class. If some class is empty the inactive edges alone suffice. Otherwise, at each $z$, either an inactive edge works for every digit or one active edge can be chosen for each class. Their union is the required edge of the new profile. Conversely, number the classes by the digits and lift each active representative to its assigned digit while preserving the reduced residues. A union of edges then supplies a hit in the requested class. Removing proper supersets throughout preserves realizability. These are **step_iff** and the partition reduction in **branches_iff**.

When all digits are gone the widths equal one. Realizability now means exactly that $S$ contains an edge. This proves **sweep_iff**. Initially the singleton interpretation is the ordinary covering problem. Taking minimal supports extracts precisely the irreducible sets, including minimality under reassignment.

## A local obstruction

For an irreducible set $S$, fix a highest prime power $p^{a+1}$ occurring among its moduli, and let $A$ consist of the multiples of this power in $S$. Theorem **surplus_guard** gives $|A|\ge p$. If $|A|=p+t$ with $t>0$, some $X\subseteq A$ satisfies
$$
 t+1\le |X|\le 2t,\qquad
 \forall d\in X,\quad d\nmid\operatorname{lcm}(A\setminus X).
$$

Each label has an integer hit by it alone, by irreducibility. Varying the highest digit of such an integer forces all $p$ colors to occur. The labels in nonsingleton classes form $X$, giving the size bounds. Two private integers belonging to distinct labels of the same color agree in the top digit. They also agree modulo every singleton label after removing the digit, since a lift to that singleton's color must be hit by it. Consequently they agree modulo every singleton label in full, yet must differ modulo each of the two original labels. This gives the claimed nondivisibility.

In particular, if $A$ survives after deleting $h$ labels from a proposed column $M$, at least $t+1$ members of $M$ must each carry some prime power occurring in at most $2t+h$ members of $M$. This is **scarce_bound**. It is a necessary condition only.
