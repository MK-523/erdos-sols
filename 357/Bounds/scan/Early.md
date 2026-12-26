# Improving the square-root term by summing prefix bounds

For every positive integer $n$ let $f(n)$ be the maximum size of a subset of $\{1,\ldots,n\}$ whose increasing list has distinct nonempty consecutive sums. Put
$$
c=\frac{106}{225},\qquad T(x)=\sqrt{2x/c}.
$$
The finite estimate (4) of Triad.md implies **both** of the following bounds for all $n$.
$$
f(n)\le cn+\sqrt{2cn}+\frac23\sqrt{2T(n)}+\frac{127}{3}. \tag{A}
$$

$$
f(n)\le cn+\sqrt{2cn}+\frac23\sqrt{2cT(n)}
       +\frac8{15}\sqrt{2T(T(n))}+\frac{191}{3}. \tag{B}
$$
One can take the minimum of these and $cn+\sqrt{2n}+21$ from Triad.md. The coefficient of $\sqrt n$ decreases from $\sqrt2$ to $\sqrt{212}/15\approx 0.970681$. The coefficients of $n^{1/4}$ in (A) and (B) are approximately $1.353320$ and $0.928885$, respectively. The next power in (B) is $n^{1/8}$. These estimates keep the linear coefficient $106/225$. They leave the question of sublinear growth open.

## The input for a fixed set

Fix any finite valid set $A$ of positive integers, and let $N_A(p)$ count its members at most $p$. For every positive integer $p$, truncating $A$ to this range leaves an initial segment, hence a valid list. Applying (4) of Triad.md to that list gives a subset $S\subseteq A$ such that
$$
\sum_{a\in S}a\le p,\qquad N_A(p)\le cp+|S|+\frac{64}{3}. \tag{1}
$$
Here $S$ consists of the early terms at threshold $p$. They form an initial segment ending with prefix sum at most $p$, or an empty segment. This is the only property of the scans used below. In particular, (1) for each $p$ can use a different $S$.

The triangular bound $|S|(|S|+1)\le 2p$ gives $|S|+1/3\le\sqrt{2p}$ when $|S|\ge1$, by squaring. This also holds for $|S|=0$ since $p\ge1$. We start with
$$
N_A(p)\le cp+\sqrt{2p}+21,\qquad p=0,1,\ldots . \tag{2}
$$
The case $p=0$ uses positivity of all terms.

## A finite summation with a real cutoff

Suppose $b,e,d\ge0$ and $N_A(p)\le F(p)$ at every nonnegative integer $p$, where
$$
\begin{aligned}
 F(x)&=cx+b\sqrt x+e x^{1/4}+d,\\
 G(x)&=\frac c2 x^2+\frac23 b x^{3/2}+\frac45 e x^{5/4}+dx.
\end{aligned}
$$
Since $G'=F$ is increasing, for $0\le x\le y$ one has
$$
G(x)+F(x)(y-x)\le G(y). \tag{3}
$$
The Lean proof uses polynomial identities. For the square-root term take $r=\sqrt{x}$ and $s=\sqrt{y}$ in the first identity. For the fourth-root term use $r=x^{1/4}$ and $s=y^{1/4}$ in the second.
$$
\begin{aligned}
2(s^3-r^3)-3r(s^2-r^2)&=(s-r)^2(2s+r),\\
4(s^5-r^5)-5r(s^4-r^4)&=(s-r)^2(4s^3+3rs^2+2r^2s+r^3).
\end{aligned}
$$

For $n\ge1$, take $S$ in (1) with $p=n$. Define
$$
L_S(t)=\sum_{a\in S}\max(t-a,0).
$$
If $p$ is a nonnegative integer and $p\le t\le p+1$, only terms $a\le p$ can contribute, so
$$
L_S(t)=L_S(p)+(t-p)N_S(p).
$$
As $N_S(p)\le N_A(p)\le F(p)$, inequality (3) implies that $L_S(p)\le G(p)$ entails $L_S(t)\le G(t)$ throughout that unit interval. Start with $L_S(0)=G(0)=0$, induct up to $\lfloor t\rfloor$, and apply the same argument on the last fractional interval. This proves $L_S(t)\le G(t)$ for all real $t\ge0$ without a rounding loss.

On the other hand, $L_S(t)\ge |S|t-\sum_{a\in S}a\ge |S|t-n$. Thus for every $t>0$,
$$
|S|\le\frac nt+\frac c2 t+\frac23 b\sqrt t+\frac45 e t^{1/4}+d.
$$
Taking $t=T(n)$ makes the sum of the first two terms $\sqrt{2cn}$. Substitution into (1) proves
$$
N_A(n)\le cn+\sqrt{2cn}
+\frac23 b\sqrt{T(n)}+\frac45 e T(n)^{1/4}+d+\frac{64}{3}. \tag{4}
$$
This holds at $n=0$ as well by $N_A(0)=0$.

## Two applications

First use $(b,e,d)=(\sqrt2,0,21)$ from (2). Equation (4) gives (A) for $N_A(n)$. Since this holds at every threshold of the same set, apply (4) again with
$$
 b=\sqrt{2c},\quad e=\frac23\sqrt2\,(2/c)^{1/4},\quad d=\frac{127}{3}.
$$
Indeed $e x^{1/4}=(2/3)\sqrt{2T(x)}$. This gives (B) for $N_A(n)$. Taking the maximum over all valid $A\subseteq\{1,\ldots,n\}$ proves both statements for $f(n)$.

## Lean verification

Early.lean uses Lean 4.33.1 with Mathlib. In the namespace Triad357.Early, the hypothesis Scan is the integer form of (1) at all positive thresholds. The theorem triangular proves the sum bound for a finite set of distinct positive integers. Theorems segment and accumulate handle the finite summation, including the fractional interval. Theorems transfer and improve give the bound on $|S|$ and then (4). The theorems basic, first and second prove (2), (A) and (B) for $N_A$ from positivity and Scan.

With the Mathlib environment on the Lean path, run

~~~sh
lean -j2 -DwarningAsError=true Early.lean
~~~

EarlyLean.log records the axiom check. The passage from the scanned valid list to Scan uses the handwritten argument and computations of Triad.md. The new summation proof needs no additional search.
