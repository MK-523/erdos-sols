# A restriction from the radii of the endpoints

This is an additional necessary condition for the moment method. It is separate from the numerical claims. We use the notation of [Tail.md](Tail.md). Fix a label $d$ with $z=d^2/4\ge1$, and let $W=\mathbb E_x (a_{xd}-3)^2$. For $0\le b\le z-1$ and $B\ge3(1+b)/2$, put $v=z-1$ and
$$
 R=\min\left\{\sqrt{z\ell},\ \frac{(1+b)\ell}{2(v-b)}\right\},
$$
omitting the quotient if $b=v$. Then
$$
 W\ge3-m+\frac{2mp-2b(m-3)-mR}{B}-\frac{t+b^2}{B^2}. \tag{1}
$$

**Geometry.** Conditional on $|x-y|=d$, the endpoint norms have sum at least $2\sqrt z$. At most one endpoint has norm below $\sqrt{1+b}$. If $F=|x|<\sqrt{1+b}$, put $w=|(x+y)/2|$. The triangle inequality gives $\sqrt z-F\le w$. Therefore
$$
 1+b-F^2\le 2\sqrt z\,w,\qquad
 (1+b-F^2)(v-b)\le (1+b)(\sqrt z-F)^2\le(1+b)w^2 .
$$
The difference between the middle two expressions of the second chain is $(\sqrt z F-(1+b))^2$. Sum over the endpoints and take conditional expectations, using $\mathbb E[w^2\mid d]=\ell$ and $\mathbb E[w\mid d]\le\sqrt\ell$. We obtain
$$
 \mathbb E_x a_{xd}(b-r_x)_+\le m R .
$$

**Integrality.** For an integer $a\ge0$ and $r\ge-1$, we have
$$
 2(a-3)(r-b)-a(b-r)_+
 \le B(a-3)(a-2)+(r-b)^2/B .
$$
For $r\ge b$ and $a\ge3$ use $2xy\le Bx^2+y^2/B$. For $r\ge b$ and $a<3$ the left side is nonpositive. For $r<b$ the left side is $(6-3a)(b-r)$, nonpositive for $a\ge2$. For $a=0,1$ use $b-r\le b+1$ and the assumption on $B$. Averaging and using $\mathbb E(a-3)r=mp$, $\mathbb E r=0$ proves (1).

For $b=0$, $B=2$, the tangent inequality $\sqrt{z\ell}\le z/16+4\ell$ yields the simple form
$$
 W\ge3-t/4 + m(31z/32-\ell-2).
$$
For $z<1$ this last inequality also holds since its right side is at most $3-m$. As an example, at $t=2/5$, $z=28/25$, $\ell=0$, $m=53/20$, the usual bounds $W\ge|m-3|$ and $W\ge(m-3)^2+m^2p^2/t$ have maximum $0.37531$. Here (1) with $B=2,b=0$ gives $W\ge0.568$. Thus the improvement at the level of a single label is strict. No improvement of the global theorem follows from this example alone.
