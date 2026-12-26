**Research note · 25 December 2026.** The upper bound for the exponential growth of the number of valid lists drops to 1.165966. For products of independent prefix choices the bound is 1.122277. The sparse count and the separation of real block sums also admit smaller constants. These are partial results. A proof of zero density for arbitrary lists is still missing. The numerical sections include executable checks and identify the estimates reused from earlier work.

# The sparse count and a transfer estimate

For integers 1 ≤ a₁ < ⋯ < aₖ ≤ N, set S₀ = 0 and let Sᵢ be the i-th partial sum. A list is valid if all differences Sⱼ − Sᵢ with 0 ≤ i < j ≤ k are distinct. Write W(N,k) for the number of valid lists of length k, V(N) for the sum over k including zero and f(N) for the largest possible k. The question is whether f(N) = o(N).

**Sparse estimate.** For every integer g = g(k) tending to infinity with g ≤ logᴬ(2k) for a fixed A, the bound obtained here is

$$
\limsup_{k\to\infty}\frac{W(kg,k)^{1/k}}g\le K
=\frac{1020862902284648211}{2621440000000000000}<0.389429.
$$

**Why zero would suffice.** Suppose f(N) ≥ N/d for infinitely many N with d a fixed positive integer. Set k = f(N) and m = ⌊g(k)/(3d)⌋. Replace Sᵢ by (2m−1)Sᵢ + zᵢ, where z₀ = 0 and the remaining zᵢ range independently from 0 through m−1. The error in each difference is at most m−1. For large k, distinct differences have disjoint ordered ranges and the new terms lie in [1,kg]. Thus the ratio is at least m/g along this subsequence, with limit inferior at least 1/(3d). A bound tending to zero at even one growing scale would settle the problem.

## Covering the prefix choices

Allow g = N/k ≥ 1 to be bounded or polylogarithmic, and fix R and a small ρ > 0. Group indices by the bin (xⱼ₋₁N, xⱼN] of aᵢ, where xⱼ = j/R. Trim ⌈ρk⌉ at either end of each bin or discard it if too short. Trim one more position if needed to leave even lengths. Call the retained indices I. The lists admit a cover by exp(o(k)) tuples of finite menus Mᵢ of possible Sᵢ, with bin sizes recorded. Discard tuples without a valid realization. For mᵢ = |Mᵢ| the budget is

$$
\sum_{i\in I}\frac{2m_i-1}{x_{j(i)}}\le N+o(k).
$$

Write P for a factor bounded by a fixed power of log(2k), allowed to increase by fixed powers in successive estimates. Put L = ⌈(g+1) log²(2k)⌉. Divide the terms into consecutive blocks of length L, allowing a shorter final block. Record the prefix just before each block, its first term, and whether the variation within the block exceeds L². For each block exceeding that threshold record all its marks. There are at most N/L² such blocks by monotonicity. The description uses O((1+k/L+N/L) log(kN)) = o(k) bits. In the other blocks comparison with the progression given by the first term confines each mark to an integer interval of diameter at most L³. Recording bin lengths costs O(R log k).

Make a vertex for each allowed position and value. Put in an edge on four distinct positions if the four values admit a partition into pairs of equal sum. A valid assignment is independent, since two equal pair sums at four distinct positions give equal positive differences. A vertex has degree at most kP and a pair has degree at most P. Compare the choices with a fixed valid realization in the initial tuple. After two vertices are fixed, the other two actual marks must have a specified sum or signed difference up to O(L³), for one of three pairings. Signed differences at distinct positions have multiplicity one, and unordered sums of two distinct marks have multiplicity one by the same argument. There are at most P possible pairs of positions and still at most P choices including their values.

### Reducing the number of edges

Put dᵣ = k^((r−1)/3). Suppose an r-uniform multihypergraph, 1 ≤ r ≤ 4, has at most kP vertices, at least k dᵣ/P edges, maximum degree at most P dᵣ, and maximum pair degree at most P when r ≥ 2. Given an independent set, we can identify at least k/P vertices outside it by recording at most k^(2/3)P vertices with fixed tie breaking.

For r = 1 discard the support of the edges. For r ≥ 2 start an empty (r−1)-graph G. Query a vertex of maximum degree in the working graph, recording it if it belongs to the independent set. On a positive query, append its entire current link to G with multiplicity. Remove the queried vertex from the working graph. Also remove from that graph all vertices reaching degree dᵣ₋₁ in G. Keep all vertices and edges of G itself. Stop when at least half the original edges have disappeared.

Each positive query adds at least dᵣ/P edges up to the allowed powers of P. The maximum degree in G is at most dᵣ₋₁ + P by the pair bound, and its pair degree when applicable is at most P since each original edge is used once. This bounds the number of positive queries by k^(2/3)P. The removed edges require at least k/P removed vertices. Either at least k/P negative answers are known or at least k/P vertices reached the threshold, up to increasing P. In the second case G has at least k dᵣ₋₁/P edges and the given set is independent in G, so recur. The ordered positive lists and their lengths replay each query until its deterministic stopping test.

Apply this procedure repeatedly to the induced four-uniform graph until at most k²/L⁶ edges remain. Its initial degree bounds hold throughout, so a common polylogarithmic choice suffices for each application and there are at most P applications. The combined description costs o(k) bits.

### Counting the labels

For i < j let Dᵢⱼ = Mⱼ − Mᵢ and let c(z) count index pairs with z in their difference set. Then

$$
\sum_z c(z)(c(z)-1)=o(k^2).
$$

For disjoint index pairs each witness uses a surviving edge, with at most 24 orders of its roles. For pairs sharing the left or the right endpoint, the two other actual marks differ by O(L³), giving at most P choices for that pair. For opposite roles their sum differs by O(L³) from twice the actual common mark, again giving at most P choices per common index. The labels for each pair of pairs add only another polylogarithmic factor. These bounds refer to a fixed valid realization in the final tuple.

Choose 0 < δ < ρ/(2R), X = ⌊δkN⌋ and Hⱼ = ⌊(X−4L³)/(xⱼN)⌋. Use pairs from each full bin with lag from 1 through Hⱼ. Their labels are at most X and at least −2L³ by comparison with the realization. Each difference set contains at least mᵢ+mⱼ−1 labels by increasing one endpoint through its menu and then decreasing the other. Each retained index has exactly 2Hⱼ incident pairs in its bin. Adding those endpoint contributions with weight mᵢ−1/2 gives

$$
\sum_{i\in I}H_{j(i)}(2m_i-1)\le X+o(k^2).
$$

Here Hⱼ = X/(xⱼN) + O(1) for fixed R and all mᵢ are polylogarithmic, so division by X/N proves the claimed budget.

## A bound for four consecutive marks

Take finite unions of intervals A, B, C, D of positive lengths a, b, c, d. Between the two pairs of menus put the following nonnegative kernel, where p ≥ 0.

$$
K_p((u,x),(y,z))=\mathbf1_{u+y>2x,\ x+z>2y}\,e^{-p(u+z-x-y)}.
$$

We seek triples (p,β,τ) with |β| ≤ 1 giving a uniform bound for the operator norm between the two L² spaces.

$$
\|K_p\|\le(\tau/e)^2
\exp\!\left(\frac{(1+\beta)(a+d)+(1-\beta)(b+c)}2\right). \tag{1}
$$

At p = 0 use β = 0 and τ = 1 by bounding the norm by √(abcd) and applying log a ≤ a−1 to each length. For p > 0 write U = 2p. Integrating first over the outer variables gives the square of the Hilbert–Schmidt norm.

$$
f_A(t)=\int_{A\cap(t,\infty)} e^{-U(v-t)}\,dv,\qquad
\|K_p\|_{\rm HS}^2=\int_{B\times C} f_A(2x-y)f_D(2y-x)\,dx\,dy .
$$

For any E of length 2b we claim

$$
\int_E f_A^2\le 2T_U(a,b),\qquad
T_U(a,b)=\frac12\int_0^{2b}\left(\frac{e^{Ua}-1}{U(e^{U l}+e^{Ua}-1)}\right)^2\,dl .
$$

Close one gap of A by translating the whole terminal part left to touch the earlier part. The earlier contribution to f vanishes above its right endpoint. At all points below this endpoint the terminal contribution increases, and its integral after applying any fixed function Φ with Φ(0) = 0 stays unchanged over the full line by translation. For Φ(v) = (v²−t)₊, t ≥ 0, the increment Φ(v+w)−Φ(v) for w ≥ 0 is increasing in v. The integral of Φ of the whole sum therefore increases weakly. Close all gaps and minimize 2bt + ∫Φ(f) over t ≥ 0. This bounds the integral on E by the integral over the largest 2b units of measure for a single interval. The minimum follows by choosing a level with superlevel measure 2b.

For A = [0,a], f on the negative half-line equals e^(Ut)(1−e^(−Ua))/U. On [0,a] it is (1−e^(−U(a−t)))/U. Solving for the height whose superlevel set has length l gives precisely the fraction inside the integral defining T. Now apply Cauchy–Schwarz over B × C and change variable to 2x−y for fixed y, then to 2y−x for fixed x in the other factor. This gives

$$
\|K_p\|^4\le J(a,b)J(d,c),\qquad J(a,b)=bT_U(a,b).
$$

### Tangent planes and numerical parameters

J is log-concave in a and b. Indeed the logarithm of the fraction in T equals

$$
-\log U-\log\big(1+\exp(U l-\log(e^{Ua}-1))\big),
$$

which is concave. The constraint 0 ≤ l ≤ 2b is convex. For completeness, integration in l preserves this log-concavity. For two parameter choices let F₀,F₁ be the positive integrands on their intervals, with masses M₀,M₁. Let T be the increasing map equating normalized cumulative integrals. Then T′ = F₀M₁/(M₀F₁(T)). At fraction t between the parameters, substitute (1−t)l+tT(l). The integrand is at least F₀(l)^(1−t) F₁(T(l))^t and the Jacobian is at least (T′)^t by weighted AM–GM. Integration gives at least M₀^(1−t)M₁^t. The extra factor b in J is log-concave too.

Evaluation of the integral gives

$$
T_U(a,b)=\frac{H(Ua,Ub)}{2U^3},\quad
H(A,B)= A-1+e^{-A}-\log(1+w)+\frac{w}{1+w},\quad
w=(e^A-1)e^{-2B}.
$$

For q = 1 + j/20 with 1 ≤ j ≤ 30, let v = log q, w = (q−1)/q², t = w/(1+w) and h = H(v,v). The two derivatives at this point are h₁ = 1−1/q−t²q/(q−1) and h₂ = 2t². Set

$$
U=\frac4{1/v+(h_1+h_2)/h},\quad p=U/2,\quad
\beta=\frac{Uh_1}{2h}-1,\quad
\tau=\frac{(vh/2)^{1/4}}{U}\,e^{1-v/U}.
$$

The gradient of log J at (v/U,v/U) is (2(1+β),2(1−β)). Both components are positive. The tangent plane gives

$$
J(a,b)\le(\tau/e)^4\exp(2(1+\beta)a+2(1-\beta)b),
$$

which proves (1). Increasing either p or τ preserves (1), since the kernel decreases pointwise on its support. Linearly interpolating two triples is also valid. Apply Hölder to the bilinear form on nonnegative unit vectors and use geometric mean ≤ arithmetic mean for τ.

Take θ = 51/80 and R = 65536. Round p and τ upward as in the first checker below, retaining the exact β at each node. Interpolate adjacent rounded nodes at each xⱼ to achieve τⱼ = min(1, θ/xⱼ). For xⱼ ≤ θ take the zero node. The checker verifies

$$
1+2p_j\ge x_j/\theta,\qquad
\theta\left(\frac12+\frac1R\sum_{j=1}^R\frac{p_j}{x_j}\right)\le K .
$$

## From the integral to the sparse count

Return to g → ∞. For fixed α > 0 let sⱼ = α/xⱼ and μⱼ = pⱼsⱼ. Rescale all four variables in (1) by sⱼ. In the original coordinates for K with parameter μⱼ the norm picks up a factor sⱼ⁻², and each length in the exponent is multiplied by sⱼ. Thus the prefactor is at most (θ/(eα))². Pair the marks of an even string successively and multiply the kernels between adjacent pairs. Each mark occurs at most once as an outer variable and once as an inner one. Its total coefficient in the length exponent is at most sⱼ. The exponential weights telescope because u+z−x−y = (z−y)−(x−u). To undo the weights, multiply by exp(μⱼ times the range of the internal gaps). The first and last pair contribute the L² norms of their constant-one functions, with the same pair counted twice for a string of length two.

For each retained integer mark take its real replacement

$$
Y_i=\big(S_i+i(i+1)/2+z_i\big)/g,\qquad 0\le z_i<1.
$$

Every second difference within a retained string is positive, since the deterministic correction adds 1 and the random part loses less than 2 before division by g. The internal gaps have range at most k/R + O(k/g). Each mark has a menu of length mᵢ/g. Fix the b excluded terms, in at most (ekg/b)^b ways, with the empty choice counted once. The retained integer marks determine everything else by forward recursion. Distinct choices give disjoint cells of volume g^(−|I|). Ignoring compatibility across strings only increases their combined volume.

The endpoint factors cost exp(o(k)) since R is fixed and menu lengths are polylogarithmic. The cover budget gives ∑ mᵢ/(gxⱼ₍ᵢ₎) ≤ k/2 + o(k) because g tends to infinity. First take k to infinity and then ρ to zero. The excluded fraction b/k ≤ 2ρR + O(R/k) makes its normalized logarithmic cost vanish. It follows that

$$
\limsup_{k\to\infty}\frac1k\log\frac{W(kg,k)}{g^k}
\le\log\frac{\theta}{e\alpha}
+\alpha\left(\frac12+\frac1R\sum_j\frac{p_j}{x_j}\right)
\le\log\frac{\theta}{e\alpha}+\frac{\alpha K}{\theta}.
$$

Taking α = θ/K gives the sparse estimate.

## A real-valued consequence

Let Pₖ(c) be the probability that the sorted values of k independent uniform points in [0,1] have all block sums separated by at least c/k. For every fixed c > 0,

$$
\limsup_{k\to\infty}P_k(c)^{1/k}\le \frac{\max(0,K-c/2)}{e}.
$$

Multiply the terms by k. Let E be the volume of the resulting set of increasing lists in [0,k] with separation at least c, so Pₖ(c) = k! E/kᵏ. Write Sᵢ for the real partial sums. The first term is at least c for k ≥ 2 by comparing the first two-term sum with the second term. Choose a fixed mesh h > 0 so small that an integer L ≥ 2 satisfies c−2h ≤ 2hL < c. Use all Lᵏ perturbations Tᵢ = ⌊Sᵢ/h⌋ + zᵢ with zᵢ from 0 through L−1 and T₀ = 0. Every difference has error less than L in mesh units, so positivity, all block comparisons and the increasing order are preserved.

Apply the cover with N = ⌈k/h⌉+L. For each real list, some tuple covers at least exp(−o(k)) of its perturbations as a fraction. All but o(k) indices must admit all L choices in their menus, since each failure costs a factor at most 1−1/L. Record the exceptional positions in exp(o(k)) ways, exclude them, and make the remaining strings even by dropping at most one further position per string. The number of strings is at most R+o(k).

There are at most mᵢ−L+1 possible integer starts of a complete run of L in Mᵢ. Thus the retained real mark menu has length ℓᵢ at most h(mᵢ−L+1), and 2ℓᵢ+c ≤ h(2mᵢ−1)+5h. The cover yields

$$
\sum_{i\text{ retained}}\frac{2\ell_i+c}{x_{j(i)}}\le k(1+5Rh)+o(k).
$$

Use the same operators. Both second differences in a transition are at least c, so translating the outer variables u and z down by c gives an extra factor exp(−2cμⱼ) per transition, ignoring null boundaries. The total increase of internal gaps over all strings in a bin is at most k/R+Oₕ(1), since the true terms are increasing and within Oₕ(1) of their assigned bin after scaling back. Endpoint factors have logarithm bounded above by o(k). Their product uses o(k) lengths with bounded multiplicity and total O(k), so AM–GM suffices.

Use excluded terms together with retained marks as coordinates, a triangular change of determinant one. The b excluded terms have volume at most kᵇ/b!. Their exponential cost vanishes as ρ tends to zero. For each retained position the budget and the translation together save at least αc/(2θ) in the exponent by (1+2pⱼ)/xⱼ ≥ 1/θ, up to O(1) boundary losses per string for fixed parameters. Taking k to infinity, then ρ and h to zero, gives

$$
\limsup k^{-1}\log E\le\log\frac{\theta}{e\alpha}
+\frac{\alpha}{\theta}(K-c/2).
$$

Optimize in α, letting it tend to infinity when K−c/2 ≤ 0, and use Stirling’s formula.

# A smaller growth bound for all valid lists

This part extends the transfer estimates in the earlier package Erdos-357-Growth.zip. The conclusion uses its three existing positive-μ estimates at 0.10, 0.12 and 0.138, as established in Transfer.md and its checker. The new local calculations appear in the second JavaScript program below.

For an even string of consecutive marks within bin j, let Z count choices with increasing internal gaps all in the bin. Put w(m) = 2m−1. Call (μ,α) admissible if

$$
\log Z\le\alpha\sum_i w(m_i) +\mu N/R+o(N).
$$

Here k is at least a fixed positive fraction of N, and all menus are polylogarithmic. At μ = 0 one can take α = 0.23105 since log m/(2m−1) is maximal on positive integers at 2. We prove the two additional estimates (0.085,0.14605) and (0.28,0.072).

## A transfer matrix with rank corrections

Set μ = 0.085, α = 0.14605, β = 0.029, δ = 0.068. First treat four consecutive menus of sizes a,b,c,d at most three. For a chosen mark of zero-based increasing rank i in a menu of size m put ρ = i−(m−1)/2. Let σ equal ρ for size three and zero otherwise. For a pair (u,x) let

$$
G(u,x)=\mu(\rho_u-\rho_x)-\delta(\sigma_u-\sigma_x)+C(u,x).
$$

Here C is zero unless both menus have size three. In that case it is the following antisymmetric matrix indexed by the two increasing ranks.

$$
C_{ij}=A_{ij}-\delta(j-i),\qquad
A=\begin{pmatrix}
0&-0.025&0.210\\
0.025&0&0.075\\
-0.210&-0.075&0
\end{pmatrix}.
$$

Define a matrix from pairs (u,x) to pairs (y,z) by

$$
T_{ux,yz}=\mathbf1_{u+y>2x,\ x+z>2y}
\exp[-\mu(u+z-x-y)+G(u,x)-G(y,z)].
$$

The local estimate checked below is

$$
\log\|T\|_{2\to2}\le\alpha(a+b+c+d-2)+\beta(a+d-b-c). \tag{3}
$$

### A finite calculation that allows arbitrary integer gaps

For one triple index the outer menus increasingly and the middle one decreasingly. At v = (i,j,k) put t(v) = i+2j+k and H = 1+(a+c−2)/2+b−1. For the true second difference F(v) one has

$$
F(v)=1-b_0+t(v)+E(v)
$$

with b₀ an integer and E a sum of three nondecreasing functions of the separate coordinates, each starting at zero. This follows by subtracting the minimum increments 1,2,1 on the three axes. The allowed points F ≥ 1 form an upper set U. For v in U let p(v) be the minimum t(u) over allowed u coordinatewise at most v, and put p = ∞ off U. Then b₀−E(v) ≤ p(v). The checker uses 99 for infinity.

For a nonempty forbidden set put h = 1 + max t on that set. Then b₀ ≥ h. For every allowed v, p(v) ≤ h+1. Indeed, along a coordinate path to v the first allowed point is reached from a forbidden one by increasing t by at most two. If all points are allowed take h = 0 and use the original upper bound zero.

Use both thresholds H₀ = h and h+1. The first covers b₀ = h and the second covers b₀ ≥ h+1. For each axis projection vᵢ set eᵢ = max(0,H₀−p(vᵢ)). On an allowed point use the smallest of the following bounds for b₀−E(v).

$$
p(v),\qquad p(v-v_i)-e_i\quad (1\le i\le3),\qquad
H_0-\sum_i e_i.
$$

The face bounds follow by additivity. The last bound is immediate at b₀ = H₀. For b₀ > H₀ in the second case, if some p(vᵢ) ≤ H₀ then the function s−∑ max(0,s−p(vᵢ)) is nonincreasing for s ≥ H₀. Otherwise p(v) ≤ h+1 = H₀ already suffices. For the all-allowed case the first pass gives the required bound zero.

Call the resulting upper bound P(v). A triple contributes zero off U. On U its factor is bounded by

$$
\exp\!\left(\mu(P(v)-H)-\delta(\sigma_u-2\sigma_x+\sigma_y)+C(u,x)\right).
$$

Multiply the bounds for (u,x,y) and (z,y,x). The centered ranks give precisely the two G terms in T because G is antisymmetric. The two upper sets can be enumerated independently, which only enlarges the collection. The checker traverses points in coordinate order. If an immediate predecessor is allowed, the current point is mandatory. Otherwise branch on membership. The predecessor minima propagate p.

For each pair of upper sets and thresholds, the checker rounds each triple factor up to an integer divided by D = 10¹⁵. Its product matrix M thus bounds D²T entrywise. Test the sum of squared entries against D⁴ times a lower bound for the square of the right-hand norm in (3). The sum factors over the exterior marks. If this fails, test MᵀM w ≤ limit · w with strictly positive w starting at all ones and updating by MᵀM with zero components replaced by one. This suffices by taking the maximum row sum after diagonal conjugation. Reversing the four menus transposes the bound up to permutations. Of 4,988,712 cases after reversal symmetry, 3,089 require this last test and none needs more than three iterations.

### Extending the estimate to large menus

For a menu of size m choose a uniform subset of size m′ = min(m,3), independently across the four menus. Define G for a fixed pair of marks in the original menus as the conditional mean of the small-menu G given that both marks survive. It depends only on those two menus and the two chosen values. The probability of a given quadruple surviving is π = ∏(m′/m). Jensen's inequality entry by entry gives πT ≤ the mean of the restricted matrices embedded by zeros. For nonnegative unit vectors, bound the bilinear form of each restricted matrix using (3). The expected product of the norms of the restricted vectors is at most √π by Cauchy–Schwarz, since their expected squared norms equal the row and column survival probabilities. Thus the cost of extending the operator bound is at most π^(−1/2).

For m ≥ 4 one has log(m/3) ≤ 2α(m−3) since 4/3 < exp(2α) and the successive ratios decrease. This absorbs the cost into the α term of (3), leaving the β term with sizes truncated at three.

Along an even string of pairs the G terms telescope. The β coefficients cancel on interior pairs, as each is a column once and a row once. The α cost is at most α times the sum of w(m) over all positions, and the two endpoint vector norms are polylogarithmic. For the paths counted by Z, undoing the exponential weights costs at most exp(μN/R+O(1)) since the internal gaps lie in one bin and G is bounded. This proves admissibility for every finite menu size.

## Pricing two successive choices

Suppose the previous mark is S and the previous gap is a. The incoming threshold is d = S+a. Write the next two marks as d+y and S+2a+z. They require y ≥ 1 and z ≥ 2y+1. The increase of the gap over the two steps is z−y. If their menus have sizes A,B, give this transition weight

$$
\exp[-0.28(z-y)-0.025 w(A)-0.119 w(B)].
$$

After fixing two initial marks, start with mass 1/2. We maintain total mass at most one and mass at any single threshold at most 1/2. For fixed input history, an outgoing threshold fixes 2z−y. With l ways to reach it, the y's have the same parity and their largest is at least 2l−1. The value z−y is smallest there and at least 2l. Each menu has size at least l. Thus the contribution to this threshold per unit of incoming mass is at most l q^(2l) exp(−0.144w(l)) ≤ 1/2 for q = 0.756 > exp(−0.28). Check l = 1,2 and use decreasing ratios thereafter.

For the total weight before the two menu prices, let U(A,B) be the sum of the B largest values of

$$
F_A(z)=\sum_{1\le y\le A,\ 2y<z}q^{z-y}.
$$

This is an upper bound for arbitrary menus. To see this, shift all positive y values after a gap down by one. Their contribution moves two steps left in z and grows by 1/q. On this shifted support the earlier contribution is nonincreasing in z, because all earlier y values already contribute there. Consequently the sum of (F−t)₊ cannot decrease for any t ≥ 0. Indeed the increment from adding the terminal part increases with both that part and the earlier contribution. The same argument applies if the gap is at the beginning. Minimize Bt plus this sum to get the largest B entries. If the incoming threshold differs from the first menu's minimum minus one, either at most A−1 positive choices exist or all choices have y ≥ 2. The upper bound becomes max(U(A−1,B), qU(A,B)).

Put R₀ = 0 and let Rₐ bound the supremum over B of U(A,B) exp(−0.119w(B)). The checker gives 0.734, 1.051, 1.160, 1.214 for A = 1, 2, 3, ≥4 respectively. For the last bound allow all positive y. It suffices to take B ≤ 4 because 1+1/B ≤ 1.25 < exp(0.238) thereafter. For unrestricted y the odd entries at z = 2h+1 equal q^(h+1)(1−q^h)/(1−q), decreasing for h ≥ 3. After truncation at A the odd tail decreases geometrically, and each even entry is q times its preceding odd entry. In the four cases the entries at 5,7,9,11 dominate the tail from 13 onward, so checking through 12 suffices.

At most half the mass is at the exceptional threshold. The numerical test

$$
\frac{R_A+\max(qR_A,R_{A-1})}{2}\le e^{0.025w(A)}
$$

for A = 1 through 5 and constancy of the bounds thereafter give the total mass invariant. Undo the weights by telescoping the gap increases, charging 0.28 N/R. Conditioning on the first two marks costs only polylogarithmically many choices. Repeating with the first and last marks removed swaps the parities. Averaging the logarithms gives the price (0.025+0.119)/2 = 0.072.

## Integrating the prices

Take λ = 0.11163. Interpolate linearly between the following admissible points, which is valid by taking convex combinations of the logarithmic inequalities.

$$
(0,.23105),\ (.085,.14605),\ (.10,.13831),\ (.12,.12645),\ (.138,.11650),\ (.28,.072).
$$

Choose the price α(x) = min(0.23105,λ/x), and let μ(x) be its interpolated partner. Use the menu budget for the α terms. The excluded terms contribute at most log binomial(N,b) where b is the number excluded, since retained marks and excluded terms determine the list. At fixed R let ρ go to zero after N goes to infinity. The cases k/N → 0 give exp(o(N)) choices by the binomial bound. There are only N+1 lengths. Finally let R increase. This gives

$$
\limsup N^{-1}\log V(N)\le \lambda+\int_0^1\mu(x)\,dx<0.153549715,
\qquad \limsup V(N)^{1/N}<1.165966 .
$$

For adjacent nodes (u,a),(v,b) with a > λ put t = max(λ,b). The integral from λ/a to λ/t is

$$
\left(u+\frac{a(v-u)}{a-b}\right)\left(\frac{\lambda}{t}-\frac{\lambda}{a}\right)
-\frac{\lambda(v-u)}{a-b}\log(a/t).
$$

The second checker rounds down the positive odd series for the logarithm at degree 21 and rounds up each contribution. Its final exponential bound uses exp(s) ≤ 1/(1−s) at s = 0.000009715.

# Independent choices of prefix marks

Let P(N) be the largest product of menu sizes such that every assignment yields an increasing list of positive integer terms at most N with distinct block sums. Write r = (log 2)/3 and η = 5r−log 3. Then

$$
\limsup P(N)^{1/N}\le \exp(r/2-\eta/343)<1.122277.
$$

The dilation argument with two choices gives P(3N+1) ≥ 2^f(N). Thus a bound tending to one here would also suffice.

## Packing the possible differences

Let M₀ = {0}, Lᵢ = min Mᵢ, tᵢ = diam Mᵢ, mᵢ = |Mᵢ|, bᵢ = 2mᵢ−1, gᵢ = Lᵢ−Lᵢ₋₁ and cᵢ = gᵢ₊₁−gᵢ. Universal validity implies cᵢ ≥ 1+2tᵢ ≥ bᵢ for i < k and gₖ+tₖ ≤ N. Thus ∑ tᵢ ≤ N. Fix all menus of diameter exceeding a large C to their minima. This costs at most N log(C+1)/C in log product. Work with the reduced menus, sending C to infinity last.

For slopes gᵢ in an interval I, use N_I for their count and D_I for the length of I minus the sum of their weights bᵢ. Let S_I, T_I and U_I count singleton, ternary and size-at-least-four menus, and let E_I be the sum of (bᵢ−3)₊. Then

$$
3N_I=|I|-D_I+2S_I-E_I,\qquad D_I\ge-O_C(1).
$$

Indeed the sum of cᵢ−bᵢ over steps staying inside I is at most D_I plus O_C(1). Call a menu weak if it lacks Lᵢ+1. Each weak nonsingleton has cᵢ−bᵢ ≥ 2 apart from an endpoint, so there are at most S_I+D_I/2+O_C(1) weak menus in I.

The total b weight outside (N/2,2N/3] is at most N/3+o(N). Use h = 1 on (2N/3,N], and h = 2 through H on (N/(h+1),N/h]. For each pair i,i+h with both slopes in that band take all differences between the two menus. There are at least mᵢ+mᵢ₊ₕ−1 such integers, lying in (2N/3−C,N+C]. They are disjoint across pairs with four distinct endpoints by universality. If two pairs share an endpoint they have the same length and are adjacent. Taking the common mark largest and the other two smallest makes the first sum largest and the second smallest. Strict increase still puts the first below the second, so their sets are disjoint too. Losses from endpoints are O_C(H²), and the omitted low slopes cost O_C(N/H) since slopes are strictly increasing integers. Take N to infinity before H.

Put A = (N/2,4N/7] and B = (7N/12,2N/3]. Applying the elementary bound to the intervening interval gives

$$
N/2-\sum_i b_i\ge D_A+D_B-o(N).
$$

## Crossing seven-term and six-term sums

Take centers aᵢ = Lᵢ₊₇−Lᵢ with both slopes in A, and dⱼ = Lⱼ₊₆−Lⱼ with both slopes in B. They lie in (7N/2,4N] and no a equals any d. Call dⱼ bad if any menu from j through j+6 is a singleton or either endpoint is weak. There are at most 7S_B+D_B+O_C(1) bad centers in at most S_B+D_B+O_C(1) consecutive blocks. Each singleton affects one interval of seven starts and each other weak menu affects at most two starts. Furthermore

$$
\sum_j(18-d_{j+1}+d_j)_+\le12S_B
$$

since every step c is at least three except possibly at singletons and occurs at most six times.

The gap from aᵢ to aᵢ₊₁ has length at most 21+Λᵢ, with Λᵢ the sum of (cᵥ−3)₊ over v = i+1 through i+7. Flag this gap if the menu at i+7 or i+1 is weak. A step is heavy if its menu has size at least four or cᵥ > bᵥ, and light if its menu has size three and cᵥ = bᵥ. Let h, l and F count heavy steps, light steps and flagged gaps. Then h ≤ U_A+D_A+O_C(1), l ≤ T_A and F ≤ 2S_A+D_A+O_C(1).

Mark a gap if flagged, if it contains a bad d, if its seven steps include a heavy step, or if they include at least two light steps. An unmarked gap has length at most 23. Each d inside has margin at least three from each end, since both sums can be moved one unit toward one another independently, or just one can be moved if they differ by one. The d's there have spacing at least 18. Thus at most one fits.

Write e for the number of empty unmarked gaps, t for marked gaps and w for maximal runs of marked gaps. Up to bounded endpoint errors,

$$
t\le7h+\tfrac72 l+F+7S_B+D_B,\qquad
w\le h+l+F+S_B+D_B+e .
$$

For the first bound, each step occurs in at most seven gaps. For the second, a new run caused by steps requires a heavy or light step entering the window, except possibly at its first position. A consecutive block of bad centers can start another run only after skipping an empty unmarked gap. Different blocks cannot charge the same skipped gap. A run can lose an outer margin only at a flag or a d with a weak endpoint, affecting at most F+2S_B+D_B+O_C(1) runs.

Write H for the total length of the two outside portions of (7N/2,4N] beyond the extreme a's. Subtracting the sum of the seven-step contributions truncated at three gives

$$
H+\sum_i\Lambda_i\le 7(D_A+E_A)+O_C(1).
$$

Indeed each interior step is counted seven times and min(cᵥ,3) ≥ min(bᵥ,3). If there are no a's, D_A ≥ N/14−O_C(1) already suffices. In a run of j gaps containing d's, the count is at most 1 + (run length − 6 + internal spacing deficits)/18. A lost margin allows replacing six by zero. The outer pieces have the same bound without margins. Using the deficit bound once and subtracting the unmarked empty gaps gives, up to O_C(1),

$$
N_B-N_A\le\tfrac7{18}(D_A+E_A)+\tfrac23 S_B+
\tfrac16 t+\tfrac23 w+\tfrac13(F+2S_B+D_B)-e.
$$

Substitution and the identity for 3N_I yield

$$
\frac N{252}\le\frac{55}{18}D_A+3S_A+\frac52 S_B+\frac32D_B
+\frac1{18}E_A+\frac13 E_B+\frac54T_A+\frac{11}6U_A+O_C(1).
$$

Each term on the right is covered, up to bounded errors, by

$$
\frac{49}{36\eta}\left[r(D_A+D_B)+
\sum_{i:\,g_i\in A\cup B}(rb_i-\log m_i)\right].
$$

For singletons and deficits use 49r/(36η) > 5, for ternaries in A equality holds, and ternaries in B cost less. At size four the entropy loss rb−log m equals r, and each further increment increases it by at least 2r−log(5/4) > r. The losses at every size are nonnegative. The earlier packing inequality now gives log product ≤ (r/2−η/343)N + o(N) for reduced menus, since 252·49/36 = 343. Restore the discarded menus and let C grow.

# A density estimate for separated real sums

For 0 < y₁ < ⋯ < yₖ ≤ N with any two distinct nonempty consecutive blocks having sums separated by at least one, the following estimate holds.

$$
k\le \frac{8065094878811}{16382995200000}N+O(\sqrt N).
$$

After rescaling, Pₖ(c) vanishes for all sufficiently large k if c exceeds this coefficient. The earlier integer result in Erdos-357-Advances.pdf is stronger for integer terms.

## The interval that must have missing terms

Let D(J) be the length of J minus the number of terms in J. Singleton separation gives D(J) ≥ −1. For k ≥ 2, y₁ ≥ 1 by comparing y₁+y₂ with y₂. At most √(2N) endpoints have prefix sum ≤ N. At any other endpoint take the longest suffix with sum d ≤ N and write h for its length. The preceding term is at most d/h, so d > hN/(h+1). Either d > 2N/3 or h = 1 and d belongs to V = (N/2,2N/3]. Distinct suffixes have separated sums, so

$$
k\le N/2-D(V)+O(\sqrt N).
$$

## Comparing two block lengths

For r ≥ 2 and h ≥ 3r−2 integers, J inside [0,N] and K′ = (h+1)J/h, we have

$$
D(J)+(r/h)D(K')\ge r|J|/h^2-O_h(\sqrt N). \tag{2}
$$

Let A count the sums of h consecutive terms wholly in K′. They lie in (h+1)J with spacing at least h, and A is at least the number of terms in K′ minus h−1. Write m for the number in J. If m ≤ 4√N+4(h+r), use D(K′) ≥ −1 and the claim follows. Otherwise trim at most ⌈√N⌉ terms from each end of the list in J so its first and last h+r successive gaps are each Oₕ(√N). This is possible by averaging the sum of h+r consecutive gaps over candidate starts near either end. The total of all gaps is at most N.

Reindex the retained terms. Write M for their number, L for their span, eⱼ = yⱼ₊₁−yⱼ−1 and E = ∑ eⱼ = L−M+1. Their B = M−h sums bᵢ of length h+1 have gaps

$$
b_{i+1}-b_i=h+1+u_i,\qquad u_i=\sum_{j=i}^{i+h}e_j.
$$

Let xᵢ be the number of A-sums in (bᵢ,bᵢ₊₁) minus one. For r consecutive gaps starting at i put s = ∑ x over these gaps. If s = 1, some gap contains two A-sums. The two unit margins and spacing h force u ≥ 1 there. If s ≥ 2, apply the margins at the ends and h-spacing to all r+s sums. This gives ∑ u ≥ h(s−1)+2−r ≥ rs. In both cases, and trivially for s ≤ 0,

$$
s\le\sum_{j=i}^{i+h+r-1}e_j.
$$

Sum the windows. The first and last r−1 values of x are Oₕ(√N) by trimming, hence ∑ x ≤ (h+r)E/r + Oₕ(√N). The A-sums outside the extreme b's number at most (h+1)(|J|−L)/h + Oₕ(√N), using the trimmed ends and spacing h. Add the contributions, using (h+1)/h ≤ (h+r)/r, to obtain

$$
A\le m+\frac{h+r}{r}(|J|-m)+O_h(\sqrt N).
$$

The lower bound on A gives (2).

### A stronger estimate for five against six

For h = 5, (2) holds with effective r = 5/2. Use the two-gap construction above. Put q = B−1 and define

$$
W_i=\sum_{j=i}^{i+6}e_j,\quad \delta_i=W_i-x_i-x_{i+1}\ge0\quad(1\le i<q).
$$

Claim that ∑ δ ≥ (∑ x)/3 − O(√N). To each positive xᵢ with 3 ≤ i ≤ q−2 assign half of each δ from i−2 through i+1 if both neighbors are nonpositive, and a quarter of each otherwise. A δ is charged by at most four consecutive positions. If one positive is isolated, at most two others can be nonisolated. If two are isolated, there are no others. This respects every δ budget.

**Large x.** For xᵢ ≥ 2 each adjacent pair containing i with pair sum s has

$$
\delta\ge\max(5x_i-4-s,(3s-5)/2)\ge3x_i-17/5\ge2x_i/3 .
$$

The first estimate uses uᵢ ≥ 5xᵢ−4 from the single gap and the other uses the total width of two gaps. The two adjacent δ terms suffice.

**Nonisolated xᵢ = 1.** Reflect if necessary so xᵢ₊₁ ≥ 1. If xᵢ₊₁ ≥ 2 the large case gives δᵢ ≥ 2. Otherwise δᵢ ≥ 1/2 and δᵢ₋₁+δᵢ₊₁ ≥ 1. Indeed uᵢ+uᵢ₊₁ ≥ 5 and one may assume xᵢ₋₁ and xᵢ₊₂ are at most one, since otherwise the large case applies.

**Isolated xᵢ = 1.** If either neighbor is −1, one adjacent δ is at least one. Otherwise both neighbors vanish. If both second neighbors are nonpositive, then δᵢ₋₂+δᵢ₊₁ ≥ Wᵢ₋₂+Wᵢ₊₁ ≥ uᵢ ≥ 1. If a second neighbor is positive, reflect so it is xᵢ₊₂. For a value at least two use the large case. For the pattern 1,0,1 the three-gap width requires uᵢ+uᵢ₊₁+uᵢ₊₂ ≥ 4. The left side is at most 3(Wᵢ+Wᵢ₊₁)/2 by comparing coefficients. Thus δᵢ+δᵢ₊₁ ≥ 2/3.

Each positive interior xᵢ receives at least xᵢ/3, and the omitted boundary terms are O(√N). Consequently (2+1/3)∑ x ≤ 7E+O(√N). The coefficient on |J|−m becomes 3, as required.

### Combining the intervals

The third checker lists rows (h,r,i,j,k,l,v,t). Each uses J = N(i/j,k/l] with weight v/t. The weight on K′ is r/h times the weight on J. It checks that all intervals lie in V and that total weight at each right endpoint is at most one, which suffices for the half-open intervals. Partition V at these endpoints. Since D is additive and at least −1 on each piece, summing (2) gives

$$
D(V)\ge N\sum_{\rm rows}\frac vt\frac{r}{h^2}\left(\frac kl-\frac ij\right)-O(\sqrt N).
$$

Subtract this saving from one half in the suffix estimate to obtain the stated coefficient.

# Why short-block tests still leave exponential growth

Here is a limitation of the approach, using the exponential construction in Part VI of Erdos-357-Advances.pdf. The change is to allow independent rounding intervals whose width grows with the local slope. All the comparisons in this section concern distinct nonempty blocks. Call a list H-tested if it has increasing positive terms and passes every comparison of two blocks of lengths at most H. We will also compare blocks of length at most H/2 with blocks of arbitrary length.

**Barrier for the counting method.** For infinitely many N, an independent product of more than 1.0735ᴺ lists with terms at most N passes every comparison in which at least one block has length at most 0.49 log N. It also satisfies the weighted menu budget with room to spare. For the sparse version, at any growing integer scale g(k) bounded by a power of log(2k), the analogous restricted count W with a star satisfies

$$
\limsup_{k\to\infty}\frac{W^*(kg(k),k)^{1/k}}{g(k)}>0.195.
$$

Here the star means testing every comparison with one length at most 0.49 log(kg(k)). Both conclusions allow a collision involving two longer blocks. These lower bounds therefore apply only to weakened tests. They give no positive lower bound for the exponential growth rate of fully valid lists beyond one.

## Choosing the phases

Let H tend to infinity through the integers. For each prime p ≤ H divide the unit circle into ⌈H log³ H⌉ equal arcs. If M is the product of these counts, the prime number theorem gives log M = (1+o(1))H. Among the M+1 vectors formed from j H⁵ log p modulo one for 0 ≤ j ≤ M, two share a box. Take Q to be the positive difference of their indices times H⁵. Factoring each integer into primes now gives

$$
H^5\le Q\le H^5M,\qquad
\max_{1\le h\le H}\|Q\log h\|_{\mathbb R/\mathbb Z}=o(1/H).
$$

Put a = 0.41541, γ = 0.39787, T = Q+a and k = ⌊T(log 2−1/H)⌋. For a parameter B ≥ 2/γ and a common shift s in [0,1), form intervals centered at Xᵢ with lengths ℓᵢ as follows.

$$
X_i=s+BT^2e^{i/T},\qquad \ell_i=\gamma B e^{i/T},\qquad 0\le i\le k .
$$

Fix any integer P₀ in the first interval. Independently choose each Pᵢ in the corresponding closed interval among its integer points. Use the prefix marks Sᵢ = Pᵢ−P₀. The true terms are between BT−O(B) and 2BT exp(−1/H)+O(B), so their ratio is less than two for all large H. Their consecutive increases are strictly positive. Indeed at i the unrounded second difference is at least B exp(i/T), and the rounding can reduce it by at most (2γ+o(1))B exp(i/T). The estimates are uniform in B.

## Why all these choices pass the tests

Sums of equal length are strictly ordered. Suppose lengths h > l with h ≤ H collide at starts i and j. Necessarily h/l < 2. Write r = h/l and Dₕ(i) = BT² exp(i/T)(exp(h/T)−1). The two unrounded sums differ by at most (γ+o(1))B(exp(i/T)+exp(j/T)). As Dₕ(i) = BTh exp(i/T)(1+O(H/T)), we get exp((j−i)/T) = r+O(H/T) and

$$
hT\,|\log D_h(i)-\log D_l(j)|\le\gamma(1+r)+o(1).
$$

Expanding T log(exp(h/T)−1) gives T log(h/T)+h/2+O(H²/T). Multiplying the remainder by h still gives o(1). Subtract the corresponding expansion at l and use the approximation defining Q. A collision forces

$$
\frac h{1+r}\left\|a\log r+\frac{h-l}2\right\|_{\mathbb R/\mathbb Z}
\le\gamma+o(1). \tag{4}
$$

For even h−l the distance in (4) is a log r. If h−l ≥ 4 the expression on the left is at least 4a/3. For h−l = 2 one has r ≤ 5/3, and with u = log r the expression is a u/sinh u. This decreases for u > 0, so the minimum is at least (15/8)a log(5/3) > 0.39787.

For odd h−l the distance is 1/2−a log r. If h ≥ 6 the expression is at least 1−2a log 2 > γ. For h = 4 or 5 the only possibility is l = h−1 and the expression is at least (4/3)(1/2−a log(4/3)) > γ. For h = 3 and l = 2 it equals 3/5−(6/5)a log(3/2) > γ. These bounds have a fixed positive margin, contradicting (4). As the ratio of extreme terms is less than two, a block of length at most H/2 cannot equal one of length greater than H.

## Counting the products

First take B = 2/γ and N = ⌈2BT⌉. Then ℓᵢ = 2 exp(i/T). Under a common uniform shift s, the expected logarithm of the number of integer points in any interval of length x ≥ 1 is the linear interpolation Φ(x) of log m between adjacent positive integers m. This follows because the count is either ⌊x⌋ or ⌈x⌉ almost surely, with mean x. By linearity of expectation some common shift makes the log product at least the sum of these expectations. Subtracting the fixed P₀ does not change the number of choices. The limit inferior of the logarithm of the resulting product divided by N along these scales is at least

$$
\frac{\gamma}{4}\int_2^4\frac{\Phi(x)}x\,dx>\log(1.0735).
$$

For a direct check, on [m,m+1] the integral is log m · log(1+1/m) + log(1+1/m) · (1−m log(1+1/m)). Sum over m = 2,3. Also log N ≤ (1+o(1))H, so 0.49 log N ≤ H/2 eventually.

For the sparse statement put N = kg(k) and B = N/(2T), which tends to infinity. The upper endpoint bound on the terms still gives terms at most N. Here log N ≤ (1+o(1))H by the growth restriction on g. Each menu contains at least ℓᵢ−1 integers. As k/T → log 2 and B/g → (log 2)/2, the geometric mean of these lower bounds divided by g tends to

$$
\frac{\gamma\log 2}{\sqrt 2}>0.195.
$$

In both constructions the term at position i equals BT exp(i/T)(1+O(1/T)) uniformly. Its bin upper endpoint xⱼ as a fraction of N is therefore at least exp(i/T)(1−O(1/T))/2. Since mᵢ ≤ ℓᵢ+1, the sum of (2mᵢ−1)/xⱼ over all positions, divided by N, is at most

$$
2\gamma\log 2+\frac{1}{2B}+o(1)
\le 2\gamma\log 2+\frac{\gamma}{4}+o(1)<0.652
$$

for all large H. This also follows using the minimum term at each position over the whole product. If fixed bin membership is needed, condition on the marks at and adjacent to the finitely many bin boundaries for one realization. Strict increase keeps every other index in the same bin. This costs exp(o(k)) at fixed R.

The example meets the weighted budget and the convexity tests simultaneously. The covering proof for fully valid lists also controls repeated difference labels among four distinct positions. The example has no such guarantee for pairs of long blocks, so that information is a possible way past this limitation.

# Exceptional scales for approximate exponential marks

The following result gives a different obstruction. It extends the phase test in Part IV of Erdos-357-Advances.pdf by allowing a varying amplitude, slowly accumulated drift and exceptional indices. It also bounds the number of scales that can pass the test.

**Statement.** Fix λ > 0, 0 < A₀ ≤ A₁ and 0 ≤ C < 3/4. There are constants η, c > 0 depending only on these data. Call a real scale T ≥ 3 admissible if there are strictly increasing integer marks Sᵢ indexed by 0 ≤ i ≤ ⌊λT⌋ with distinct positive differences, an amplitude A in [A₀,A₁], a real b and real errors Eᵢ such that

$$
X_i=b+AT^2e^{i/T},\qquad
\sum_i |E_{i+1}-E_i|\le\frac{\eta T}{\sqrt{\log T}},\qquad
|S_i-X_i-E_i|\le C
$$

where the last inequality may fail at up to ηT indices. For every sufficiently large Y, any interval of length Y contains at most

$$
Y\exp\!\left(-c\,\frac{\sqrt{\log Y}}{\log\log Y}\right)
$$

admissible scales at mutual distance at least one. In particular this bounds integer scales. It is uniform in the location of the interval. If the total variation allowance is replaced by any prescribed o(T), the conclusion still gives o(Y) uniformly, without the displayed rate.

This concerns approximation on a segment of length proportional to the scale. It allows unbounded cumulative drift. There is no argument here forcing an arbitrary dense valid list to contain such a segment or requiring it to exist at many scales.

## A collision test with drift

Choose 1 < r < min(2,exp(λ/3)). First take T ≥ √Y and H tending to infinity with H ≤ √log Y. For integers j in [H,rH] consider the circular phases

$$
z_j(T)=T\log j+j/2\pmod1.
$$

We show that for admissible T these phases must be separated by κ/H for some fixed κ > 0. Choose σ, ε so that

$$
1/4<\sigma<\min(1/2,1-C),\qquad
0<\epsilon<1/4,\qquad \sigma+3\epsilon<1-C .
$$

Suppose h > l in the band have phase distance less than κ/H. Define Dₕ(i) = Xᵢ₊ₕ−Xᵢ, and let L be the nearest integer to

$$
T\log\frac{e^{h/T}-1}{e^{l/T}-1}
=T\log(h/l)+(h-l)/2+O(H^2/T).
$$

The rounding discrepancy y is at most κ/H+O(H²/T) in absolute value. Then Dₗ(i+L) = Dₕ(i) exp(−y/T). Since Dₕ(i) = O(TH), choose κ sufficiently small depending only on the fixed data and ε to get

$$
|D_h(i)-D_l(i+L)|<\epsilon
$$

for 0 ≤ i ≤ ⌊λT/3⌋. Both blocks lie in the segment, because 0 < L ≤ T log r + O(H+1).

On these indices, each of the following two pairs becomes uniformly distributed modulo one as Y increases.

$$
(D_h(i),X_i+E_i),\qquad (D_h(i),X_{i+L}+E_{i+L}).
$$

To see this, apply the Fourier criterion. Ignoring an additive constant, any fixed nonzero integer frequency pair gives a phase B exp(i/T)+mEᵢ₊ₛ with s equal to 0 or L. If m ≠ 0 then |B| is of order T² since the D term has order TH = o(T²). If m = 0 then |B| is of order TH. Take any fixed positive integer difference in i. The drift in the differenced phase has mean absolute value o(1) by the total variation bound. The other term has form b′ exp(i/T) with |b′| tending to infinity and |b′| = O(T).

Here is an elementary exponential sum justification. If |b′|/T tends to zero, successive phase increments are monotone, of order |b′|/T and away from the next integer, giving a sum O(T/|b′|). If the ratio stays bounded below, remove increments within distance d of an integer. They occupy O(dT+1) indices because the increments change by order 1/T and traverse a bounded range. The remaining bounded number of intervals each give O(1/d). Both estimates follow by writing a summand as its forward difference divided by exp(2πi times its phase increment) minus one, and summing by parts. On a monotone arc at distance d from integers the reciprocal has size and total variation O(1/d). Let d tend to zero. These two cases suffice by subsequences. All fixed nonzero shift correlations thus tend to zero. Averaging over J fixed shifts and applying Cauchy–Schwarz bounds the squared normalized sum by 1/J+o(1), and J can tend to infinity. This proves both assertions uniformly by the same subsequence argument.

Require Dₕ(i) within ε of an integer and both starting marks with drift within σ of integers. By inclusion-exclusion using the two pair distributions, the fraction satisfying all three conditions is at least 2ε(4σ−1)+o(1), which stays positive. Remove the at most 4ηT starts using an exceptional endpoint. Also remove the starts where the drift across either block has magnitude exceeding ε. Summing absolute increments across the two blocks shows that the latter removals number at most

$$
\frac{2rH}{\epsilon}\frac{\eta T}{\sqrt{\log T}}\le\frac{2\sqrt2 r\eta}{\epsilon}T .
$$

Take η sufficiently small. A start remains. For each block the nearest integers at its endpoints are forced because the respective distances to the target integers are at most σ and σ+3ε, strictly less than 1−C. Both integer differences must be the very same integer nearest Dₕ(i). This contradiction proves the spacing claim.

## Counting the scales using primes and even lengths

For a set of scales separated by one, surround each T by an interval of radius δ/H for a fixed small δ > 0. All phase differences vary there by at most δ log r/H. Choose δ to ensure that each interval retains separation κ/(2H). We bound the total length of these intervals by averaging over a real parameter t in an interval of length at most Y+2.

Give each prime p ≤ rH a circle coordinate xₚ. For every integer j in the band put

$$
Z_j(x)=j/2+\sum_{p\mid j} v_p(j)x_p\pmod1
$$

where vₚ(j) is the exponent of p in j. At xₚ = t log p these are exactly the phases above. Write G for the set where all the Z values have separation at least κ/(4H). Under independent uniform circle coordinates,

$$
\mathbb P(G)\le\exp(-c_0 H/\log H)
$$

for a fixed c₀ > 0. Indeed, first reveal all coordinates except those of primes in [H,rH]. The even lengths in the band are already determined, since their prime factors are at most rH/2 < H. There are at least (r−1)H/3 even lengths for large H. If their phases are too close G is impossible. Otherwise disjoint arcs of radius κ/(8H) around them have total length bounded below by a positive constant. Each unrevealed prime length has its own independent uniform phase and must miss this union. The prime number theorem supplies order H/log H such primes. This is the reason for using even lengths as well as prime lengths.

### Transferring the probability estimate to an interval of scales

Convolve the indicator of G on the product of circles with independent Fejér kernels, one per prime. Use the kernel and integer parameters

$$
F_m(u)=\frac1m\left|\sum_{j=0}^{m-1}e^{2\pi i j u}\right|^2,\qquad
m_p=\left\lceil D H\log(rH)/\log p\right\rceil
$$

with a sufficiently large fixed D. Write P for the resulting nonnegative trigonometric polynomial. Its mean is the probability of G. Under the p-th kernel the probability that the shift has circular magnitude larger than κ log p/(8H log(rH)) is O(1/(Dκ)), by integrating the bound 1/(4m‖u‖²). If no coordinate exceeds its threshold then every Z moves by at most κ/(8H), since ∑ vₚ(j) log p = log j. Therefore wherever the original separation is at least κ/(2H),

$$
P(x)\ge\prod_{p\le rH}(1-O(1/(D\kappa)))\ge \exp(-c_0 H/(2\log H)).
$$

The last step follows by taking D large, using the prime number theorem again.

Every frequency vector of P has |nₚ| < mₚ, hence ∑ |nₚ| log p ≤ C₁H² with a fixed C₁. On the line xₚ = t log p a nonzero vector gives frequency log(a/b) for distinct positive integers a,b ≤ exp(C₁H²), by unique factorization. Its magnitude is at least exp(−C₁H²). There are at most exp(O(H)) frequency vectors, since each coordinate has O(H log H) possibilities and there are O(H/log H) primes. Every coefficient has magnitude at most one. Integrating the finite Fourier expansion over the scale interval gives the upper bound

$$
\int P((t\log p)_p)\,dt
\le (Y+2)\exp(-c_0H/\log H)+\exp(C_2H^2).
$$

Take H = ⌊b√log Y⌋ for small fixed b > 0 such that b ≤ 1 and C₂b² < 1/2. The short intervals surrounding the separated scales are disjoint and each contributes at least (2δ/H) exp(−c₀H/(2 log H)). Divide the upper bound by this contribution, absorb the polynomial factor into the exponent, and add O(√Y) scales below √Y. This proves the stated estimate.

For a general variation bound v(T) = o(T) take H tending to infinity more slowly, still at most b√log Y, with H sup over T ≥ √Y of v(T)/T tending to zero. The removals from drift are then o(T). The resulting fraction of admissible scales is bounded by a constant times H exp(−c₀H/(2 log H)) plus o(1), which tends to zero.

# Reproducible calculations

Run each block independently in a JavaScript environment with BigInt. All inequalities used for the numeric certificates rely on integer operations. The checks cover the displayed constants and the local finite enumerations. The covering, operator, and crossing arguments still require mathematical review. These additions have no Lean verification.

## 1. Sparse bound

The logarithm uses the odd expansion in (x−1)/(x+1) through degree 59, with the geometric upper tail. For the exponential on [0,4], twice the first omitted term bounds the Taylor tail. The printed numerator before division by 10¹²R is 7265839305280322.

```javascript
class F {
  constructor(a,b=1n) {
    a=BigInt(a);b=BigInt(b); if(!b)throw new Error("zero");if(b<0n){b=-b;a=-a}
    let x=a>0n?a:-a,y=b;while(y){let r=x%y;x=y;y=r}this.a=a/x;this.b=b/x;
  }
  add(z){z=Q(z);return new F(this.a*z.b+z.a*this.b,this.b*z.b)}
  sub(z){z=Q(z);return new F(this.a*z.b-z.a*this.b,this.b*z.b)}
  mul(z){z=Q(z);return new F(this.a*z.a,this.b*z.b)}
  div(z){z=Q(z);return new F(this.a*z.b,this.b*z.a)}
  pow(n){n=BigInt(n);return new F(this.a**n,this.b**n)}
  le(z){z=Q(z);return this.a*z.b<=this.b*z.a}
  lt(z){z=Q(z);return this.a*z.b<this.b*z.a}
  floor(p=1n){return new F((this.a*BigInt(p))/this.b,p)}
  ceil(p=1n){return new F((this.a*BigInt(p)+this.b-1n)/this.b,p)}
  str(){return this.a+"/"+this.b}
  dec(){return Number((this.a*100000000000000n)/this.b)/1e14}
}
const Q=(x,y=1n)=>x instanceof F?x:new F(x,y)
const ck=(b,msg="failed")=>{if(!b)throw new Error(msg)}
const B=10n**18n;
function logPos(x){ck(Q(1).le(x));let z=x.sub(1).div(x.add(1)),p=z,s=Q(0);for(let i=0;i<30;i++){s=s.add(p.mul(2).div(2*i+1));p=p.mul(z).mul(z)}
return [s.floor(B),s.add(p.mul(2).div(61).div(Q(1).sub(z.pow(2)))).ceil(B)]}
function expUp(x){ck(Q(0).le(x)&&x.le(4));let y=Q(1),s=y;for(let i=1;i<=30;i++){y=y.mul(x).div(i);s=s.add(y)}return s.add(y.mul(x).div(31).mul(2)).ceil(B)}
function node(q){
let [l,r]=logPos(q), w=q.sub(1).div(q.pow(2)),t=w.div(w.add(1)),[wl,wr]=logPos(w.add(1)),s=Q(1).div(q),h0=l.sub(1).add(s).sub(wr).add(t),h1=r.sub(1).add(s).sub(wl).add(t);
ck(Q(0).lt(h0));
let a=Q(1).sub(s).sub(t.pow(2).mul(q).div(q.sub(1))),b=t.pow(2).mul(2)
ck(Q(0).lt(a)&&Q(0).lt(b))
let u0=Q(4).div(Q(1).div(l).add(a.add(b).div(h0))).floor(B),u1=Q(4).div(Q(1).div(r).add(a.add(b).div(h1))).ceil(B)
let v=Q(4).sub(l.mul(4).div(u1)).ceil(B)
let f=r.mul(h1).mul(expUp(v)).div(2).div(u0.pow(4))
let D=1000000,lft=0,rt=D
while(rt-lft>1){let m=(lft+rt)>>1; if(f.le(Q(m,D).pow(4)))rt=m;else lft=m}
ck(f.le(Q(rt,D).pow(4)))
return [u1.div(2).ceil(D),Q(rt,D)]
}
function derive(R,theta,step=10){
let pts=[[Q(0),Q(1)]]; for (let i=step+1;i<=Math.floor(5*step/2);i++)pts.push(node(Q(i,step)))
let u=0n,d=10n**12n,idx=0
for(let j=1;j<=R;j++){
  let x=Q(j,R),v=theta.div(x)
  if(Q(1).le(v))continue
  while(v.lt(pts[idx+1][1]))idx++
  let [a,b]=pts[idx],[c,e]=pts[idx+1]
  ck(v.le(b)&&e.le(v)&&a.lt(c))
  let p=a.add(c.sub(a).mul(b.sub(v)).div(b.sub(e)))
  ck(x.le(theta.mul(p.mul(2).add(1))))
  let y=p.div(x); u+=(d*y.a+y.b-1n)/y.b
}
let K=theta.mul(Q(1,2).add(Q(u,d*BigInt(R))))
console.log(step,R,theta.str(),String(u),K.str())
return K}
ck(derive(65536,Q(51,80),20).lt(Q(389429,1000000)))
```

## 2. Two additional local estimates and integration

The second program checks both new local prices. It prints the number of cases, the number needing a positive-vector test and the maximum iteration count. The final integer divided by 10²⁰ bounds the logarithmic growth rate. The three reused positive-μ estimates need the earlier transfer program.

```javascript
// x denotes x/100000. exp(x) is in [L(x),U(x)]/D.
// Taylor through 40. The tail times D is <=2D*5^41/41!<1.
const D=10n**15n, B=BigInt, ok=p=>{if(!p)throw Error('failed')},
 max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b, cache=new Map();
function E(x){
 if(!cache.has(x)){
  ok(Math.abs(x)<=500000);
  let n=1n,d=1n;
  for(let j=40;j;j--){d*=B(100000*j);n=d+B(x)*n}
  cache.set(x,D*n/d);
 }
 return cache.get(x)
}
const L=x=>E(x)-2n,U=x=>E(x)+2n,w=a=>2*a-1;

// Pair node. P(h) is an upper bound for D times q^h.
const P=h=>1n+D*756n**B(h)/1000n**B(h);
ok(756n*L(28000)>1000n*D && 4n*L(23800)>5n*D);
ok(1756n*P(3)<1000n*D);
for(let l of [1,2])ok(B(2*l)*P(2*l)<L(14400*w(l)));
ok(3n*P(2)<2n*D);
let R=[0n,734n,1051n,1160n,1214n,1214n];
for(let a=1;a<=5;a++){
 let f=[];
 for(let z=3;z<=12;z++){
  let s=0n;
  for(let y=1;2*y<z&&(a>=4||y<=a);y++)s+=P(z-y);
  f.push(s)
 }
 f.sort((x,y)=>x>y?-1:1);
 let s=0n;
 for(let b=1;b<=4;b++){
  s+=f[b-1];ok(1000n*s<R[a]*L(11900*w(b)))
 }
 ok(D*(1000n*R[a]+max(756n*R[a],1000n*R[a-1]))<2000000n*L(2500*w(a)))
}

// Every exponent is given in units of 1/100000.
const [mu,alpha,beta,delta,h1,h2,h3]=[8500,14605,2900,6800,-2500,21000,7500];
ok(3n*L(2*alpha)>4n*D);
let memo=new Map();
function patterns(a,b,c){
 const N=a*b*c,H=1+(a+c-2)/2+b-1,v=[],out=[];
 const key=100*a+10*b+c;
 if(memo.has(key))return memo.get(key);
 function visit(l){
  if(l===N){
   let h=0;
   for(let l=0;l<N;l++)if(v[l]===99)
    h=Math.max(h,1+l%a+2*(Math.floor(l/a)%b)+Math.floor(l/(a*b)));
   for(let pass=0;pass<2;pass++){
   h+=pass;
   let f=v.map((p,l)=>{
    let i=l%a,j=Math.floor(l/a)%b,k=Math.floor(l/(a*b));
    let t=(a==3?i-1:0)+(b==3?2*(j-1):0)+(c==3?k-1:0);
    if(p===99)return 0n;
    let e=y=>Math.max(0,h-v[y]);
    p=Math.min(p,v[i+j*a]-e(k*a*b),v[i+k*a*b]-e(j*a),v[j*a+k*a*b]-e(i),
       h-e(i)-e(j*a)-e(k*a*b));
    let shift=0;
    if(a===3&&b===3){
      const u=2-j;
      shift=[0,h1,h2,-h1,0,h3,-h2,-h3,0][i*3+u]-delta*(u-i)
    }
    return U(mu*(p-H)-delta*t+shift)
   }),W=[];
   for(let i=0;i<N;i+=a){
    let s=0n;for(let j=i;j<i+a;j++)s+=f[j]*f[j];
    W.push(s)
   }
   out.push({f,W});
   }
   return
  }
  let i=l%a,j=Math.floor(l/a)%b,k=Math.floor(l/(a*b));
  let t=Math.min(i?v[l-1]:99,j?v[l-a]:99,k?v[l-a*b]:99);
  if(t===99){v[l]=99;visit(l+1);t=i+2*j+k}
  v[l]=t;visit(l+1)
 }
 visit(0);memo.set(key,out);return out
}
let count=0,extra=0,depth=0;
for(let a=1;a<=3;a++)for(let b=1;b<=3;b++)
for(let c=1;c<=3;c++)for(let d=1;d<=3;d++){
 if(a>d||a===d&&b>c)continue;
 let X=patterns(a,b,c),Y=patterns(d,c,b);
 let limit=L(2*(alpha*(a+b+c+d-2)+beta*(a+d-b-c)))*D**3n;
 let swap=Array.from({length:b*c},(_,i)=>b*c-1-i%b*c-Math.floor(i/b));
 for(let x of X)for(let y of Y){
  count++;
  let hs=0n;
  for(let i=0;i<b*c;i++)hs+=x.W[i]*y.W[swap[i]];
  if(hs<=limit)continue;
  extra++;
  let M=[];
  for(let j=0;j<b;j++)for(let i=0;i<a;i++){
   let row=[];
   for(let k=0;k<c;k++)for(let l=0;l<d;l++)
    row.push(x.f[i+a*(b-1-j+b*k)]*y.f[l+d*(c-1-k+c*j)]);
   M.push(row)
  }
  let w=Array(c*d).fill(1n),s=0;
  while(true){
   s++;ok(s<=10);
   let v=M.map(row=>row.reduce((t,z,i)=>t+z*w[i],0n));
   let next=w.map((_,i)=>v.reduce((t,z,j)=>t+z*M[j][i],0n));
   if(next.every((z,i)=>z<=limit*w[i]))break;
   w=next.map(z=>z||1n)
  }
  depth=Math.max(s,depth)
 }
}
console.log(count,extra,depth)

let nodes=[[0,23105],[8500,14605],[10000,13831],
 [12000,12645],[13800,11650],[28000,7200]], X=11163n,S=X*D;
for(let i=1;i<nodes.length;i++){
 let [u,a]=nodes[i-1].map(B),[v,b]=nodes[i].map(B);
 if(a<=X)break;
 let t=max(b,X),d=a-b,h=v-u,y=0n;
 for(let j=1n;j<=21n;j+=2n)y+=2n*D*(a-t)**j/(j*(a+t)**j);
 let z=X*((a-t)*(u*d+a*h)*D-h*a*t*y);
 S+=(z+a*t*d-1n)/(a*t*d)
}
ok(S<153549715n*(D/10000n));
ok(1000000n*U(15354)*1000000000n<1165966n*D*999990285n);
console.log('checks passed',String(S))
```

## 3. Real separation

This checker evaluates the weighted interval sum and verifies the pointwise overlap condition.

```javascript
class F {
  constructor(a,b=1n) {
    a=BigInt(a);b=BigInt(b); if(!b)throw new Error("zero");if(b<0n){b=-b;a=-a}
    let x=a>0n?a:-a,y=b;while(y){let r=x%y;x=y;y=r}this.a=a/x;this.b=b/x;
  }
  add(z){z=Q(z);return new F(this.a*z.b+z.a*this.b,this.b*z.b)}
  sub(z){z=Q(z);return new F(this.a*z.b-z.a*this.b,this.b*z.b)}
  mul(z){z=Q(z);return new F(this.a*z.a,this.b*z.b)}
  div(z){z=Q(z);return new F(this.a*z.b,this.b*z.a)}
  pow(n){n=BigInt(n);return new F(this.a**n,this.b**n)}
  le(z){z=Q(z);return this.a*z.b<=this.b*z.a}
  lt(z){z=Q(z);return this.a*z.b<this.b*z.a}
  floor(p=1n){return new F((this.a*BigInt(p))/this.b,p)}
  ceil(p=1n){return new F((this.a*BigInt(p)+this.b-1n)/this.b,p)}
  str(){return this.a+"/"+this.b}
  dec(){return Number((this.a*100000000000000n)/this.b)/1e14}
}
const Q=(x,y=1n)=>x instanceof F?x:new F(x,y)
const ck=(b,msg="failed")=>{if(!b)throw new Error(msg)}
const rows=[
[4,2,1,2,8,15,1,1],[5,Q(5,2),8,15,5,9,1,1],
[8,3,5,9,128,225,1,1],[9,3,128,225,72,125,3,8],
[10,4,128,225,512,891,5,16],[13,5,128,225,72,125,5,16],
[13,5,72,125,65,112,1,1],[16,6,65,112,10,17,1,1],
[20,7,10,17,25,42,2,3],[40,14,25,42,3,5,1,1],
[50,17,3,5,29,48,1,1]];
let charges=[],C=Q(1,2);
for(let [h,r,i,j,k,l,v,t] of rows){
 r=Q(r);let a=Q(i,j),b=Q(k,l),w=Q(v,t),m=Q(h+1,h);
 ck(h===5||r.mul(3).sub(2).le(h))
 charges.push([a,b,w],[a.mul(m),b.mul(m),w.mul(r).div(h)]);
 C=C.sub(w.mul(r).mul(b.sub(a)).div(h*h));
}
for(let [a,b] of charges){
 ck(Q(1,2).le(a)&&a.lt(b)&&b.le(Q(2,3)));
 let sum=Q(0);
 for(let [l,u,w] of charges)if(l.lt(b)&&b.le(u))sum=sum.add(w);
 ck(sum.le(1))
}
ck(C.lt(Q(492285,1000000)));console.log(C.str())
```

## 4. Lower bounds for the weakened tests

The fourth program verifies the strict inequalities in the exponential construction using rational intervals for logarithms.

```javascript
class F {
  constructor(a,b=1n) {
    a=BigInt(a);b=BigInt(b); if(!b)throw new Error("zero");if(b<0n){b=-b;a=-a}
    let x=a>0n?a:-a,y=b;while(y){let r=x%y;x=y;y=r}this.a=a/x;this.b=b/x;
  }
  add(z){z=Q(z);return new F(this.a*z.b+z.a*this.b,this.b*z.b)}
  sub(z){z=Q(z);return new F(this.a*z.b-z.a*this.b,this.b*z.b)}
  mul(z){z=Q(z);return new F(this.a*z.a,this.b*z.b)}
  div(z){z=Q(z);return new F(this.a*z.b,this.b*z.a)}
  pow(n){n=BigInt(n);return new F(this.a**n,this.b**n)}
  le(z){z=Q(z);return this.a*z.b<=this.b*z.a}
  lt(z){z=Q(z);return this.a*z.b<this.b*z.a}
  floor(p=1n){return new F((this.a*BigInt(p))/this.b,p)}
  ceil(p=1n){return new F((this.a*BigInt(p)+this.b-1n)/this.b,p)}
  str(){return this.a+"/"+this.b}
  dec(){return Number((this.a*100000000000000n)/this.b)/1e14}
}
const Q=(x,y=1n)=>x instanceof F?x:new F(x,y)
const ck=(b,msg="failed")=>{if(!b)throw new Error(msg)}
const B=10n**18n;
function logPos(x){ck(Q(1).le(x));let z=x.sub(1).div(x.add(1)),p=z,s=Q(0);for(let i=0;i<30;i++){s=s.add(p.mul(2).div(2*i+1));p=p.mul(z).mul(z)}
return [s.floor(B),s.add(p.mul(2).div(61).div(Q(1).sub(z.pow(2)))).ceil(B)]}
function expUp(x){ck(Q(0).le(x)&&x.le(4));let y=Q(1),s=y;for(let i=1;i<=30;i++){y=y.mul(x).div(i);s=s.add(y)}return s.add(y.mul(x).div(31).mul(2)).ceil(B)}
const a=Q(41541,100000),g=Q(39787,100000),[l2,u2]=logPos(Q(2)),
 [l3,u3]=logPos(Q(3)),[l,u]=logPos(Q(3,2)),[v,z]=logPos(Q(4,3)),
 [e,f]=logPos(Q(5,3));
ck(g.lt(a.mul(15).mul(e).div(8)));
ck(g.lt(Q(3,5).sub(a.mul(6).mul(u).div(5))));
ck(g.lt(a.mul(4).div(3)));
ck(g.lt(Q(1).sub(a.mul(u2).mul(2))));
ck(g.lt(Q(4,3).mul(Q(1,2).sub(a.mul(z)))));
ck(g.mul(u2).mul(2).add(g.div(4)).lt(Q(652,1000)));
ck(Q(195,1000).pow(2).mul(2).lt(g.mul(l2).pow(2)));
let I=l2.mul(l).add(l.mul(Q(1).sub(u.mul(2)))).add(l3.mul(v))
 .add(v.mul(Q(1).sub(z.mul(3))));
ck(Q(0).lt(Q(1).sub(u.mul(2)))&&Q(0).lt(Q(1).sub(z.mul(3))));
ck(logPos(Q(10735,10000))[1].lt(g.mul(I).div(4)));
console.log("barrier checks passed")
```
