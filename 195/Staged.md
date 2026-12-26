# Few progressions from every start, with a linear bound on their gaps

**Theorem.** There is one enumeration of the integers satisfying both of the following.

* Every ordered four-term progression $a,b,c,d$ of step $h$ has $|h|<5|a|$.
* For every fixed $a$, the number of such progressions starting at $a$, counting both signs, is $O(|a|/\log(2+|a|))$ with an absolute constant.

This is a different construction from [the direction theorem](Direction.md). It gives a bound that is uniform in the starting integer. There is no assertion that the union of the step sets over all starting integers has density zero.

## The rank

Use the cost $C(u)$ of [the four-interval construction](ScaleOrder.md), which satisfies $3u\le C(u)\le25u$. For $x\ne0$ let $m(x)=\lfloor\log_{4096}|x|\rfloor$, and put $m(0)=0$. Define
$$
 s(n)=\left\lfloor\frac{n-\lfloor\sqrt n\rfloor}{2}\right\rfloor,\qquad
 J_n(x)=(n-s(n))(x\bmod2)+J_{s(n)}(\lfloor x/2\rfloor),\qquad J_0(x)=0.
$$
The recursion is used for $n>0$. It assigns integer weights to successive binary digits. Define the denominator $D_x=64^{J_{m(x)}(x)}$ and the price
$$P_x=\left\lfloor\frac{256 C(|x|)}{D_x}\right\rfloor.$$
Sort by increasing price. Break ties in the order $0,-1,1,-2,2,\ldots$. This is a one-sided enumeration since $J_n(x)\le n$, giving $D_x^2\le |x|$ for $x\ne0$, and consequently the prices tend to infinity. The Lean implementation encodes the order as an injective natural rank $2^{P_x}+\operatorname{tag}(x)$, where the tag is the zero-based position in this tie order.

## Why small starting terms still work

Increasing $n$ by one increases $J_n(x)$ by zero or one. Indeed $s(n)$ increases by zero or one, so exactly one of the two parts of the recursion can increase, and the assertion follows inductively. The first digit with positive weight strictly dominates all the lower ones since $n-2s(n)\ge\lfloor\sqrt n\rfloor$.

In any three-term progression $b,c,d$, at a common level $n$ the values $J_n(b),J_n(c),J_n(d)$ alternate strictly or are all equal. To see this, drop successive common parities and divide by two. The first parity that differs gives alternation, or the level reaches zero.

Suppose $4|a|\le|b|$ in a progression. Let $B=|b|$, $C'=|c|$, $E=|d|$. Then $7B\le4C'\le9B$, $E=2C'-B$, so $m(b)\le m(c)\le m(d)$. Take $n=m(c)$. If there is a strict increase in the three common-level $J_n$ values, the actual denominator increases by a factor at least 64 on that pair. The cost ratio is at most $(25/3)(9/4)<19$, so the price drops strictly even after rounding.

Otherwise the three common-level values are equal, so $D_b\le D_c\le D_d$. The four-interval calculation gives either
$$256 C(C')+B\le256 C(B),\qquad\text{or}\qquad
  256 C(E)+C'\le256 C(C').$$
Since $D_b\le B$ and $D_c\le C'$, one of the two prices drops by at least one. Therefore $|b|<4|a|$ in any ordered occurrence, proving the linear bound.

## Divisibility in an annulus

For integers $k,n,r\ge0$ define
$$
 T(k,z)=(33\cdot 4^k-32\cdot2^k)z^2.
$$
Suppose $b,c,d$ occur in order and form a progression, and each of their magnitudes lies in $[4096^n,4096^{n+r})$. Then
$$T(k,4r+1)\le n\quad\Longrightarrow\quad 4^k\mid c-b. \tag{1}$$
Here no starting term is needed.

On either adjacent pair $x,y$, a gain of more than $4r$ in the common-level $J_n$ would give a gain of at least $2r+1$ at the actual levels. The denominator would grow by a factor at least $64^{2r+1}$, while $|y|<64^{2r}|x|$. This contradicts price order. Thus whenever $n\ge (4r+1)^2$, the leading parity must agree throughout the triple because its advantage over all remaining bits is at least $4r+1$. Halve the triple after subtracting the common parity and repeat at level $s(n)$.

To perform $2k$ halvings one can use
$$T(k,z)\ge z^2,\qquad s(s(T(k+1,z)))\ge T(k,z).$$
For the latter put $L=2^k z^2$. Then $T(k+1,z)=4T(k,z)+64L$ and its square root is at most $12L$ for integer $z\ge1$. Two applications of $s$ give the stated inequality. Monotonicity of $s$ finishes the induction proving (1).

## Counting at a fixed start

Put $A=|a|$ and $m=m(a)$. It suffices to consider large $m$. Each of $|b|,|c|,|d|$ is at most $16A<4096^{m+2}$. For each occurrence let $r\ge1$ be the first integer with
$$\min(|b|,|c|,|d|)\ge4096^{m+2-r}.$$
The case of a zero term is included in the final remainder below.

For $r\le m/2$ take $n=m+2-r$. Use the largest $k\ge0$ with $33\cdot4^k(4r+1)^2\le n$, using $k=0$ if there is no such integer. In all cases $4^k\mid h$ by (1) or trivially, and $4^{-k}=O((r+1)^2/m)$. By minimality of $r$, for at least one $i=1,2,3$,
$$|a+ih|<4096^{m+3-r}.$$
This puts $h$ in at most three intervals, each of length $O(A\cdot4096^{-r})$. Counting multiples of $4^k$ gives
$$O\left(1+\frac{A}{m}(r+1)^2 4096^{-r}\right)$$
choices for that $r$. Summing gives $O(A/m)$, since $m=O(A/m)$. The remaining occurrences, including a zero term, have some $|a+ih|<4096^{m+2-\lfloor m/2\rfloor}=O(\sqrt A)$, giving another $O(\sqrt A)$ possibilities. This proves the counting bound.

## Verification

[Staged.lean](Staged.lean) verifies the rank, the linear bound, (1) as `annulus`, and a separate finite alternative `sparse` using only the standard library and [ScaleOrder.lean](ScaleOrder.lean). The final summation in the last section is a written deduction. Run Lean 4.33.1 in this directory.

```sh
build=$(mktemp -d)
lean -o "$build/ScaleOrder.olean" ScaleOrder.lean
LEAN_PATH="$build" lean Staged.lean
```
