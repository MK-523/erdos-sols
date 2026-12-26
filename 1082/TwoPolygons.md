# Two regular polygons and the exact loss of one length

**Result.** Let $m\ge5$ be coprime to $6$. Take two concentric regular $m$-gons of distinct positive radii, on the same rays or offset by half a step. Assume no three vertices are collinear. Their $2m$ vertices determine either
$$
 (3m-1)/2\quad\text{or}\quad (3m-3)/2
$$
distinct positive distances. The smaller number is attained in **each** orientation. In particular this gives the exact minimum in these orientations for every prime $m\ge5$.

For all sufficiently large $m$ coprime to $6$, the minimum over **arbitrary relative angles** is also $(3m-3)/2$. Indeed any other orientation has $m$ mixed lengths and $(m-1)/2$ from each polygon. By [Classification.md, §1](Classification.md#1-loss-from-coincidences-between-different-pairs-of-radii) only $O(1)$ coincidences can occur, giving $2m-O(1)$ lengths. This is the only use of that estimate.

This refines the [leading term for two radii](AllRadii.md) on a restricted class. Here we require two **full** polygons of equal size. Deleting vertices from larger polygons of other orders could lead to a different loss.

## 1. Three lists

Put $\zeta=\exp(2\pi\mathrm i/m)$ and $K=\mathbb Q(\zeta)$, with indices taken modulo $m$. Write
$$
 c_j=\zeta^j+\zeta^{-j},\qquad A_j=2-c_j,\qquad g_j=c_j-1.
$$
As $m$ is odd, the two orientations after a similarity are the sets $\{\zeta^j\}$ and $\{t\zeta^j\}$ for real $t\ne0$ with $|t|\ne1$. The negative sign gives the half-step orientation. Either polygon may be scaled to radius one. The lists of squared lengths are
$$
 U_a=A_a,\qquad V_a=t^2 A_a\quad(a\ne0),\qquad
 W_b=1+t^2-c_b t .
$$
Each index is identified with its negative, and within a list there are no further repetitions. Thus the sum of the list sizes is $(3m-1)/2$. We show that at most one equality between entries of different lists can occur.

If $U_i=V_j$, then $t\in K$, since $A_i=-(\zeta^{i/2}-\zeta^{-i/2})^2$ and similarly for $j$. Here $i/2$ is an index modulo $m$. The equality $U_a=W_b$ is precisely
$$
 t^2-c_b t+g_a=0. \tag{1}
$$
An equality $V_a=W_b$ gives the same equation in $1/t$. We can interchange the lists $U,V$ this way, scaling the whole picture by $1/t$.

## 2. Short signed sums and norms

We give the requisite cyclotomic details. A vanishing signed sum of at most nine $m$th roots of unity, with each term given sign $+1$ or $-1$, splits into cancellations of identical roots with opposite signs and possibly a rotated regular $5$-gon or $7$-gon with all signs the same.

Induct on $m$, the case $m=1$ being clear. For a prime $p$ with $p^2\mid m$, group by the exponent modulo $p$ of $\zeta$. The extension over $\mathbb Q(\zeta^p)$ has degree $p$, so each coefficient vanishes separately. Induct on the smaller orders. If $m$ is square-free, take its smallest prime $p$ and write each root uniquely as a $p$th root times an $(m/p)$th root. The coefficients of the $p$ powers of a primitive $p$th root must all be equal because the degree over the smaller field is $p-1$. If all vanish, induct as before. Otherwise $p\le9$, all groups are nonempty and some group has only one term since $2p>9$. Every other coefficient equals this single signed root. Subtracting it gives a vanishing sum of at most $9-(p-1)+1\le6$ signed $(m/p)$th roots. All prime factors of $m/p$ exceed $p\ge5$, so induction gives only cancellations there. Each group reduces to the same single signed root, as required. The extension degrees follow from the cyclotomic degree formula. Two nontrivial polygons cannot fit in nine terms.

In particular balanced sums of eight terms have only cancellations. There is no vanishing six-term signed sum with four terms on one side and two on the other, or with all signs equal. Nor is there a vanishing nine-term signed sum with sign counts five and four or with all signs equal.

For a nonzero index $j$ write $d_j=\operatorname{ord}(\zeta^j)$, and put $d_0=1$. The absolute field norm to $\mathbb Q$ of $1-\zeta^j$, raised to $1/[K:\mathbb Q]$, is
$$
 \Phi_{d_j}(1)^{1/\varphi(d_j)}
 =
 \begin{cases}
 p^{1/\varphi(d_j)}, & d_j\text{ a power of a prime }p,\\
 1, &\text{otherwise}.
 \end{cases} \tag{2}
$$
The formula for $j\ne0$ comes from multiplying over primitive conjugates, and the evaluation follows by induction in $\prod_{d\mid n,\,d>1}\Phi_d(1)=n$. In particular if $A_i/A_j$ is a unit and one order is a prime power, the two orders must coincide.

## 3. Uniqueness of a self-pair coincidence

A second equality $U_k=V_l$ in addition to $U_i=V_j$ gives $A_i A_l=A_j A_k$. Taking signed square roots using §1 yields
$$
 c_{(i+l)/2}-c_{(i-l)/2}
 =\pm(c_{(j+k)/2}-c_{(j-k)/2}).
$$
This is a balanced relation of eight roots. On each side the two indices of $c$ are distinct up to sign since neither of the corresponding original indices is zero. Thus §2 forces equality up to sign of the two pairs of indices, allowing interchange. Adding and subtracting shows that the unordered pair of sign classes of $i,l$ equals that of $j,k$. The matching $i=\pm j$ would give $|t|=1$. Therefore the two coincidences are identical.

## 4. Which mixed coincidences can have $t\in K$?

Here is a useful fact about varying embeddings. If $\zeta^b$ is outside the subgroup generated by $\zeta^a$, choose a prime $p$ with $v_p(d_b)>v_p(d_a)$, using $v_p$ for prime exponents. Among embeddings fixing a prescribed image of $\zeta^a$, the images of $\zeta^b$ include a rotated grid of $p$ equally spaced points with at most one missing. Indeed starting with an allowed exponent $r$ coprime to $m$, vary it by multiples of
$$
 m/p^{v_p(m)-v_p(d_b)+1}.
$$
This fixes $\zeta^{ar}$ and advances $\zeta^{br}$ by a primitive $p$th root. Every prime divisor of $m$ except possibly $p$ divides the step, so at most one residue in the grid is forbidden. A missing point is possible only when $v_p(d_b)=1$.

**Claim.** If (1) holds with $t\in K$ and no three vertices collinear, then $d_a=5$.

Indeed $t$ is real and $K/\mathbb Q$ is abelian, so all its conjugates are real. Apply an embedding sending $\zeta^a$ to $\exp(2\pi\mathrm i/d_a)$. If $\zeta^b$ goes to $\exp(\mathrm i\theta)$, nonnegativity of the discriminant in (1) gives
$$
 |\sin\theta|\le2\sin(\pi/d_a). \tag{3}
$$
Suppose $d_a\ge7$. We first show that $\zeta^b$ belongs to the subgroup of $\zeta^a$. Otherwise take the grid above. Of the two arcs of radius $\pi/p$ about $\pi/2,3\pi/2$, at least one contains a retained point, giving $|\sin\theta|\ge\cos(\pi/p)$. This contradicts (3) when $p\ge7$ or $d_a\ge11$.

The only case left has $d_a=7$, with no excess prime in $d_b$ except $5$. A full five-point grid has a point within $\pi/10$ of $\pi/2$ modulo $\pi$, again impossible. If a point can be missing, $d_b$ divides $35$ and is divisible by $5$. When the seventh-root part is fixed and the fifth-root part varies over its primitive values, the missing point has argument $2\pi s/7$ for an integer $s$. Its distance to $\pi/2$ modulo $\pi$ is at least $\pi/14$. If this was the closest point, a retained point has distance at most $\pi/5-\pi/14=9\pi/70$. Otherwise the distance is at most $\pi/10$. In both cases $|\sin\theta|\ge\cos(9\pi/70)>2\sin(\pi/7)$, a contradiction.

Now write $2b=ka$ modulo $m$. By (3), $|\sin(\pi k/d_a)|\le2\sin(\pi/d_a)$, so $k=0,\pm1,\pm2$ modulo $d_a$. Indeed $\sin(3\pi/d_a)>2\sin(\pi/d_a)$ for $d_a\ge7$. For $b=0$ the discriminant is $4A_a$, and for $b=\pm a/2$ it is $3A_a$. A square in $K$ would require $\sqrt{-1}$ or $\sqrt{-3}$ respectively in $K$, impossible by the cyclotomic degree formula since $(m,6)=1$. These two exclusions work also for $d_a=5$.

Finally if $b=\pm a$ the roots are $1$ and $g_a$. The first is excluded. The second gives a collinear triple. The line through the unit vertices of indices $0,3a$ has equation
$$
 \Re(e^{-3\pi\mathrm i a/m}z)=\cos(3\pi a/m).
$$
It contains $g_a\zeta^a$ by the triple-angle identity. Those two unit vertices are distinct since $3\nmid m$. This proves the claim and also excludes $b=\pm a$ for $d_a=5$.

## 5. Two mixed coincidences

For $t\notin K$, two different coincidences with the same list $U$ are impossible since (1) would give two different monic quadratics over $K$ with the same root. Likewise for the list $V$. Coincidences with both lists would give proportional quadratics
$$
 t^2-c_b t+g_a=0,\qquad g_e t^2-c_f t+1=0.
$$
Thus $g_a g_e=1$ and $c_f=g_e c_b$. If $d_a\ge7$, some embedding has $0<g_a<1$ and consequently $g_e>1$, impossible. Similarly $d_e\ge7$ is impossible. We are left with $d_a=d_e=5$.

Write $\phi=(1+\sqrt5)/2$. At order five the two possible values of $c_a$ are $\phi^{-1},-\phi$, and those of $g_a$ are $-\phi^{-2},-\phi^2$. Choose the embedding with $g_e=-\phi^2$, so that $c_a=\phi^{-1}$. Keeping this fifth-root image fixed, $|c_b|\le 2/\phi^2$ is required throughout. If $\zeta^b$ is outside the order-five group, the grid argument of §4 gives some image with $|c_b|\ge2\cos(\pi/5)>2/\phi^2$, by using arcs about zero and $\pi$. In the order-five group the only possibility is $c_b=c_a$, already excluded. Thus proportional quadratics are impossible for any $t$ in the configuration.

Now let $t\in K$. By §4 any coincidence with $U$ or $V$ uses a self-pair index of order five. If there is such a coincidence, $t$ is a unit by (1) or its reciprocal, since $g_a$ is a unit. Consider first two coincidences with $U$, given by $(a,b)$ and $(e,f)$. We must have $c_a\ne c_e$, since otherwise the coincidences are identical. Subtraction gives
$$
 (c_b-c_f)t=c_a-c_e=\pm\sqrt5.
$$
The difference $c_b-c_f$ factors up to a root of unity into $(1-\zeta^{b-f})(1-\zeta^{b+f})$. By (2) its normalized absolute norm $\sqrt5$ forces both orders to be five. Indeed each factor contributes at most $1/4$ to the exponent of $5$, with equality only at order five. Hence $b,f$ belong to the order-five subgroup. But $b=0,\pm a,\pm a/2$ exhaust that subgroup, all excluded in §4. The same argument applies to two coincidences with $V$.

For one coincidence with each list, if $c_a\ne c_e$ then $g_a g_e=1$ and the two equations force proportionality since $t\ne0$. If $c_a=c_e$, adding the formulas for $c_b,c_f$ gives
$$
 c_b+c_f=c_a(t+1/t).
$$
Fix the fifth-root image with $c_a=-\phi$. The right side has magnitude at least $2\phi$ in every such embedding, so $|c_b|\ge2\phi-2$. If $b$ is outside the order-five subgroup, the grid of §4 gives an image with $|c_b|\le2\sin(\pi/5)<2\phi-2$ using arcs about $\pi/2,3\pi/2$. Membership in that subgroup was already excluded. This rules out all pairs of mixed coincidences.

## 6. A self-pair coincidence and a mixed coincidence

Suppose both occur. Interchange the polygons if necessary to have $U_a=W_b$ and write $U_i=V_j$. Consequently $t\in K$, $d_a=5$ and $t$ is a unit. In every embedding the two possibilities for $g_a$ and $|c_b|\le2$ give from (1)
$$
 |t|\le 1+\sqrt{1+\phi^2}<2.91 .
$$
When $c_a=-\phi$ we further have
$$
 |t|\ge \sqrt{1+\phi^2}-1>0.9. \tag{4}
$$

Put $d=d_j$. If $d<25$ then it is prime under our assumptions on $m$, and $d_i=d$ by (2). If $d\ne5$, choose an embedding sending $\zeta^i$ to $\exp(2\pi\mathrm i/d)$ and $c_a$ to $-\phi$, possible independently by the Chinese remainder theorem. Since $i\ne\pm j$, we get
$$
 |t|=\sqrt{A_i/A_j}\le\frac{\sin(\pi/d)}{\sin(2\pi/d)}<0.9,
$$
contradicting (4). If $d=5$, choose the embedding with $|t|=\phi^{-1}$, possible since $i,j$ have different sign classes. Then (4) requires $g_a=-\phi^{-2}$, giving $c_b=t+g_a/t=0$. An odd-order root of unity cannot have zero real part.

For $d\ge25$ fix the image $\zeta^j=\exp(2\pi\mathrm i/d)$. If $\zeta^i$ is outside the subgroup of $\zeta^j$, use §4 with $i$ in the role of the varying index. Some retained point is within angular distance $2\pi/p$ of $-1$, even allowing one missing point. Thus $\sqrt{A_i}/2\ge\cos(\pi/5)$ for some such embedding, impossible since
$$
 \sqrt{A_i}/2=|t|\sin(\pi/d)\le 2.91\sin(\pi/25).
$$
Hence $i=kj$ modulo $m$. Since
$$
 \frac{\sin(3\pi/d)}{\sin(\pi/d)}=1+2\cos(2\pi/d)>2.91,
$$
the upper bound forces $k=\pm1,\pm2$ modulo $d$. The first gives $|t|=1$. In the second case $t=\pm c_{j/2}$ and (1) reduces to
$$
 1+c_j+c_a=\pm(c_{b+j/2}+c_{b-j/2}).
$$
This is one of the forbidden nine-term relations of §2. This finishes the exclusion of a second coincidence.

## 7. Attainment and collinearity

Take either sign of $t=1/c_{1/2}$, where the index denotes division modulo $m$. Then $0<|t|<1$ and $U_1=V_2$ by the double-angle identity. No three points on one circle are collinear. A triple with two unit vertices of indices $i,j$ and one other vertex of index $k$ would require
$$
 t\cos(\pi(2k-i-j)/m)=\cos(\pi(i-j)/m).
$$
Both cosines are nonzero since $m$ is odd. Each is a signed $c_l/2$ for some index $l$, so the equation gives $c_s=\pm c_{1/2} c_l$ for suitable $s,l$. The same form results if the two radii are interchanged. Expanding the product gives a forbidden six-term relation of §2. Thus no three are collinear and the unique coincidence is realized, as claimed.
