# Partial balance under Euclidean projection

Willy Nilsson with substantial AI assistance from ChatGPT and Codex · 29 December 2026

**Exploratory lemma.** This note studies a step toward the open weighted inequality in [Adaptive, Proposition 5](Adaptive.pdf). It does not settle that inequality. None of the exponents in [Precision](Precision.pdf) or [SharpCrossing](SharpCrossing.pdf) depend on this note. This is a written argument offered for review, with no priority claim or formal verification.

Let C be a complete CAT(0) Euclidean cone with vertex o. Put $|x|=d(o,x)$ and $[x,y]=(|x|^2+|y|^2-d(x,y)^2)/2$, equal to the product of the radii times the cosine of their angle. Positive weights $\lambda_i$ balance a finite list $x_1,\ldots,x_n$ if $\sum\lambda_i[x_i,z]\le0$ for every z. By evaluating the quadratic sum of distances along rays this is equivalent to having the barycenter at o.

**Claim.** For a balanced list and any designated two indices, say 1,2, there exist vectors $e_i\in\mathbb R^n$ satisfying
$$
 |e_i|=|x_i|,\quad |e_i-e_j|\le d(x_i,x_j),\quad
 \Big\langle \lambda_1e_1+\lambda_2e_2,\ \sum_i\lambda_i e_i\Big\rangle\le0 .
$$
If C embeds isometrically in a spectral space, the vectors may be chosen so that for all nonnegative radial multipliers and all nonempty subsets I,
$$
 W(\{r_i e_i:i\in I\})\le\delta(\{r_i x_i:i\in I\}).
$$
Here W is normalized Gaussian width and $\delta$ is shared-label price. We may absorb the weights into the original radii. Indeed the contraction condition is equivalent to $\langle e_i,e_j\rangle\ge [x_i,x_j]$, homogeneous in the two radii separately.

## One step

Use first variation and the completed tangent cone as in [Bridson and Haefliger](https://doi.org/10.1007/978-3-662-12494-9), II.3.6 and II.3.19. At any nonzero barycenter b, the tangent logarithms of the original points are balanced with the same weights by the first variation of the minimized sum of squared distances. The tangent cone at b splits as a product of the radial line with a complete CAT(0) cone. For $v=b/|b|$ and $a_i=[v,x_i]$,
$$
 \log_b(r x_i)=(r a_i-|b|,\ r x_i'),\qquad |x_i'|^2=|x_i|^2-a_i^2.
$$
This formula holds at an arbitrary nonzero b by the flat sector of the two rays, a line for opposite rays. The map $x_i\mapsto(a_i,x_i')$ is nonexpanding by CAT comparison and preserves the radii. At a barycenter the residual vectors $x_i'$ are balanced by testing tangent balance on the second factor.

For details on splitting, each tangent vector Z has squared distance $(t-a)^2+h^2$ to the radial line at parameter t by the individual sectors and completion. The strip argument in [SharpCrossing, Lemma 3](SharpCrossing.pdf), gives a parallel line through Z. Parametrize these lines by their projection to the radial line. For two lines L,M the distance $d(L(s),M(s+t))$ is constant in s by convexity and boundedness. Call it g(t). CAT comparison gives convexity of $g(t)^2-t^2$. The path through the radial line at $t/2$ gives $g(t)\le |t|+O(1/|t|)$ at both ends, so that convex function is constant. This proves the product assertion. The zero-coordinate slice is a closed convex cone preserved by radial dilations.

The [spectral extension and joint convexity laws](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L693-L725) show $\delta(\{\log_b y_i\})\le\delta(\{y_i\})$. Indeed use the completed tangent cone embedded by geodesic germs in a pointed ultralimit with scale $1/\epsilon$. Joint convexity bounds the unscaled price on $[b,y_i]_\epsilon$ by $\epsilon\delta(\{y_i\})$. At subsequent steps take the tangent of the whole current product at the point with earlier Euclidean coordinates zero and residual coordinate b. The tangent is the product of the Euclidean factor and the residual tangent by componentwise geodesic germs. Keep all common translations in the extracted coordinates throughout. At the end the [flat diagonal law](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L819-L842) gives W, which ignores those translations. This works simultaneously for the radial multipliers, by the logarithm formula.

## Selection of coordinates

Fix $\epsilon>0$. Start with all weights one and residuals the given vectors. At each step j the residuals are balanced with weights $1+c_i$ where $c_i\ge0$ for i=1,2 and zero otherwise. Choose $I_j$ among 1,2 with larger residual radius. Stop if both vanish. Increase $c_{I_j}$ by $d_j$, defined as $\epsilon$ plus the largest increase that still gives balance. This largest increase exists since the inequalities are closed and testing against that nonzero residual bounds it. The resulting barycenter is nonzero. Use its direction to extract coordinates $a_{ij}$ by the preceding step, leaving the new residuals balanced for the new weights $1+c_i^j$.

Write $T_j=\sum_i(1+c_i^j)a_{ij}$. By radial minimization $T_j$ is the radius of the barycenter times the sum of the weights. Just before the last increase by $\epsilon$ the residuals were balanced, hence
$$
 0<T_j\le\epsilon a_{I_j j}.
$$
Write $A_j=a_{1j}+a_{2j}$ and $S_j=\sum_i a_{ij}$. Then
$$
 \sum_{j=1}^N A_j S_j
   = \sum_{j=1}^N A_j T_j
         -\sum_{j=1}^N d_j\sum_{k=j}^N a_{I_j k} A_k .
$$
The first sum on the right is bounded by $\epsilon(|x_1|+|x_2|)^2$ by Cauchy–Schwarz and $\sum_j a_{ij}^2\le |x_i|^2$.

Let $y_i^N$ be the residual vectors after N steps and $r_i^N=|y_i^N|$. The second term on the right, with its minus sign, is at most
$$
 B_N=c_1^N(r_1^N)^2+c_2^N(r_2^N)^2
                  +(c_1^N+c_2^N)[y_1^N,y_2^N].
$$
Indeed, for $i=I_j$, $i'=3-i$, radius preservation and nonexpansion from the start of step j through N imply
$$
 \sum_{k=j}^N a_{ik} A_k+(r_i^N)^2+[y_i^N,y_{i'}^N]
 \ge (r_i^{j-1})^2+[y_i^{j-1},y_{i'}^{j-1}]
 \ge r_i^{j-1}(r_i^{j-1}-r_{i'}^{j-1})\ge0.
$$
Multiply by $d_j$ and sum.

## Boundary term

At a finite stop $B_N=0$. Otherwise drop the superscript N temporarily and put $K=\sum_{i>2}|x_i|$, $L=(1+c_1)r_1+(1+c_2)r_2$. Testing balance against the two residual unit directions gives
$$
 |(1+c_1)r_1-(1+c_2)r_2|\le K .
$$
This holds also if a radius vanishes. When both are positive, let $\theta$ be their angle. Test balance at their angular midpoint when $\theta<\pi$ to get $L\cos(\theta/2)\le K$, also true for $\theta=\pi$. Thus
$$
 B_N=(r_1-r_2)(c_1 r_1-c_2 r_2)+(c_1+c_2)r_1r_2(1+\cos\theta)
 \le K|r_1-r_2|+2\max(r_1,r_2)\min(L,K^2/L).
$$
Drop the angular term if a radius vanishes. Both radii are nonincreasing and must have the same limit. Otherwise all late increases go to the same index with positive limiting radius, contradicting the weighted difference bound since $d_j\ge\epsilon$. If the limit is positive then $L\to\infty$ since the coefficients have divergent sum. If it is zero, use $\min(L,K^2/L)\le K$. This gives $\limsup B_N\le0$ and also
$$
 r_1^2+r_2^2+2[y_1^N,y_2^N]\longrightarrow0 .
$$

Finish each finite construction by successively extracting any nonzero residual along its own direction until all residuals vanish. Start with the first designated one if it is nonzero. Its inner product with the second is preserved exactly and thereafter its residual vanishes. The norm of the sum of the designated pair in these extra coordinates therefore tends to zero by the last display. If the iteration stopped, the two extra contributions are already zero. The norm of the total sum in those coordinates is bounded by $\sum_i|x_i|$. Pass to a convergent subsequence of the resulting Euclidean lists placed isometrically in $\mathbb R^n$ by their linear spans. The inner product in the claim is at most $\epsilon(|x_1|+|x_2|)^2$ in this limit. Let $\epsilon$ decrease to zero, passing to another subsequence. All width inequalities are closed by the Gaussian formula. This proves the claim.

## Four-ray consequence

For four unit rays a,b,c,d balanced with weights $(1,k,1,k)$ for $k>0$, designate the first and third. With $U=e_a+e_c$, $V=e_b+e_d$ the theorem gives
$$
 \|U\|^2+k\langle U,V\rangle\le0 .
$$
Thus the two sums have nonpositive inner product and $\|U\|\le k\|V\|$. Balance holds at an interior intersection of the two opposite geodesics and at a weighted geometric median away from the four sites by first variation. At an intersection each pair of opposite unit directions balances on its own by the triangle inequality for angles. At an intersection one may take k arbitrarily small. The lemma does not force both Euclidean sums to vanish in the same list. This remaining issue matters for the full weighted conjecture.
