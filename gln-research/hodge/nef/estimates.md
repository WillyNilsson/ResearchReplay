# Sharp Hodge norm estimates under nef descent

**Willy Nilsson** · Research draft · 29 December 2026

Developed with substantial AI assistance. This is a proposed proof, open to correction. No claim of priority or independent verification.

The principal result addresses Xiangru Zeng, *Inequalities for intersection numbers from Hodge–Riemann relations*, [arXiv 2611.17841v1](https://arxiv.org/abs/2611.17841v1), Remark 3.4(3). The main comparison theorem below concerns ordinary finite-dimensional polarized Lefschetz modules. It does not assume or establish that the completed class ring in [constantterm/gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474) is such a module.

The main result gives the sharp total squared norm for restriction to a collection of nef quotients. The proof factors a product of the restriction and pushforward maps through all pairwise quotients. As an application we obtain a sharp constant of $(3+\sqrt5)/2$ in place of $25$ in Zeng's four-dimensional estimate and its polynomial consequence. The normalization of the Hodge norm matters, so we distinguish the factorial convention in Theorem 1 from the unweighted convention in Theorem 2.

## Main estimate

Let $A=\bigoplus_{k=0}^d A^k$ be a finite-dimensional real polarized Lefschetz module with invariant graded Poincaré pairing $I$, with an open convex cone of commuting polarizations. Elements in its closure will be called nef. The notation includes Poincaré duality algebras with $I(x,y)=\deg(xy)$. We work over the reals. The operator bounds extend by complexification with the induced Hermitian norms. Fix a polarization $L$. For a nef $Z$ set

$$
 A_Z=A/\ker Z,\qquad p_Z x=\bar x,\qquad i_Z\bar x=Zx,
 \qquad I_Z(\bar x,\bar y)=I(x,Zy).
$$

By the descent lemma, $A_Z$ is polarized of degree $d-1$ by the image of the original cone. The zero module is permitted. Products of nef classes give iterated descent. We use exactly this external theorem, cited as Cattani–Kaplan–Schmid, Lemma 1.16, and Kashiwara–Kawai, Theorem 2.1.5, in Amini–Huh–Larson, [arXiv 2511.02026v2](https://arxiv.org/abs/2511.02026v2), Lemma 4.5. Cattani's [arXiv 0707.1352](https://arxiv.org/abs/0707.1352), Theorem 3.2, is another useful reference for descent.

Our convention for the Hodge norm is

$$
  \|x\|_{A}^2=I(x,*_A x),\qquad
 *_A L^j a=(-1)^s\frac{j!}{(m-j)!}L^{m-j}a,
 \quad a\in P_A^s=\ker(L^{m+1}|_{A^s}),\quad m=d-2s.
$$

The Lefschetz decomposition is orthogonal. Thus the squared norm of $L^j a$ is

$$
 \frac{j!}{(m-j)!}(-1)^s I(a,L^m a).
$$

Every norm on a quotient uses the same convention with its own dimension and the image of $L$. A dagger denotes the Hilbert adjoint. A transpose for the Poincaré pairing will be called a transpose explicitly.

**Theorem 1.** Suppose $L=\sum_{a\in D} Z_a$ with each $Z_a$ nef and $D$ finite. In degree $k$ define

$$
 P:A^k\longrightarrow\bigoplus_a A_{Z_a}^k,\qquad P x=(p_a x)_a,
 \qquad J:\bigoplus_a A_{Z_a}^{k-1}\longrightarrow A^k,\qquad Jv=\sum_a i_a v_a.
$$

Then

$$
  P^\dagger P-JJ^\dagger=(d-2k)\,1,
  \qquad P^\dagger P\le(d-k)\,1,
  \qquad JJ^\dagger\le k\,1.                                  \tag{1}
$$

The constants are sharp. In the one-string module $\mathbb R[L]/(L^{d+1})$, with the one-term decomposition, both are equalities in every degree. Arbitrarily many terms can be used by subdividing $L$ into positive scalar multiples.

**Proof of the identity.** Put $\Lambda=*_A L *_A$, and use analogous notation on the descents. The commutator $[\Lambda,L]$ acts by $d-2k$ in degree $k$. We first verify

$$
 p_a\Lambda_A-\Lambda_{A_{Z_a}}p_a= *_{{A_{Z_a}}}p_a *_A=i_a^\dagger.          \tag{2}
$$

Write $B=A_{Z_a}$. If $u$ is primitive in degree $s$ with $m=d-2s$, then

$$
      p_a u=b+Lc,\qquad b\in P_B^s,\quad c\in P_B^{s-1}.
$$

Indeed, $L^{m+1}p_a u=0$, and any contribution $L^j v$ from primitive degree $s-j$ in $B$ has highest power $m-1+2j$, so all $j\ge2$ are excluded. Terms in unavailable degrees are zero. On $L^j u$ both sides of (2) are

$$
 jL^{j-1}b-(m+1-j)L^j c,
$$

using $\Lambda_A L^j u=j(m+1-j)L^{j-1}u$. The first term is read as zero at $j=0$. The last equality in (2) follows from $p_a$ and $i_a$ being transposes for the Poincaré pairings. Transposing (2) gives $\Lambda_A i_a-i_a\Lambda_B=p_a^\dagger$, since both stars and both lowering operators are self-transpose for their pairings. Therefore

$$
  [\Lambda_A,Z_a]=p_a^\dagger p_a-i_a i_a^\dagger.                 \tag{3}
$$

Sum over $a$ to get the first equality of (1). This derivation is algebraic and does not require differentiation.

**Proof of the bounds.** Induct on $d$. For $d=0$ there is nothing to prove. At $k=0,d$ one total map vanishes, and the identity gives the result. For $0<k<d$, write $B_a=A_{Z_a}$ and

$$
 C_{ab}=A/\ker(Z_a Z_b)=(B_a)_{Z_b}=(B_b)_{Z_a}.
$$

The identifications respect both the Poincaré pairing and $L$, hence are isometries. Let

$$
 P':\bigoplus_b B_b^{k-1}\longrightarrow\bigoplus_{b,a} C_{ba}^{k-1},
 \qquad J':\bigoplus_{a,b} C_{ab}^{k-1}\longrightarrow\bigoplus_a B_a^k
$$

be the direct sums of the corresponding total maps on the descents. Let $S$ interchange the two indices via the above isometry. The elementary identity

$$
                            PJ=J'SP'                              \tag{4}
$$

holds because the $(a,b)$ block sends $\bar v\in B_b^{k-1}$ to $\overline{Z_b v}\in B_a^k$ on either side. Each $B_a$ has dimension parameter $d-1$, and the decomposition of $L$ descends to it. Thus the induction hypothesis gives

$$
  \|PJ\|^2\le \|J'\|^2\|P'\|^2\le k(d-k).
$$

Put $T=JJ^\dagger$. Equation (1)'s identity gives $P^\dagger P=T+(d-2k)1$, a commuting pair. Consequently

$$
 \|PJ\|^2=\|P T P^\dagger\|=\|T^{1/2}P^\dagger P T^{1/2}\|
       =\|T(T+(d-2k)1)\|.
$$

Every eigenvalue $t\ge0$ of $T$ satisfies $(t-k)(t+d-k)\le0$, so $t\le k$. The other inequality follows by subtraction. This completes the proof.

## Products, mixed data and a higher-degree inequality

Write $(n)_s=n(n-1)\cdots(n-s+1)$ for a falling factorial. For each of $s$ stages choose a possibly different finite nef decomposition $L=\sum_a Z_{j,a}$. For a tuple $\alpha$ define $W_\alpha=Z_{1,\alpha_1}\cdots Z_{s,\alpha_s}$. Iteration of (1) gives

$$
 \sum_\alpha\|p_{W_\alpha} x\|_{A_{W_\alpha}}^2\le (d-k)_s\|x\|_A^2,
 \qquad
 \left\|\sum_\alpha i_{W_\alpha} v_\alpha\right\|_A^2\le
 (k+s)_s \sum_\alpha\|v_\alpha\|_{A_{W_\alpha}}^2,                \tag{5}
$$

for $x\in A^k$, $v_\alpha\in A_{W_\alpha}^k$, and $k+s\le d$. Both constants remain sharp. The decomposition at any stage can even depend on the preceding choices, by iteration on a tree. For a single product of classes $0\preceq Z_j\preceq L$, use the decomposition $Z_j+(L-Z_j)$ and discard the other terms. This gives bounds without any choice of an inverse Lefschetz map on unknown ambient classes.

For comparison with Zeng use the unweighted norm

$$
 G_{A,k}(x)=\sum_j(-1)^{k-j} I(a_j,L^{d-2k+2j}a_j),
 \qquad x=\sum_j L^j a_j\in A^k,\quad k\le d/2,
$$

where $a_j$ is primitive of degree $k-j$. In middle degree $G_{A,k}=\|\cdot\|^2$. The weight in the Hodge norm on the $j$th component is $j!/(d-2k+j)!$, so $\|x\|^2\le G_{A,k}(x)/(d-2k)!$. If $s=d-2k$, (5) gives

$$
  \sum_\alpha G_{A_{W_\alpha},k}(p_{W_\alpha} x)
      \le {d-k\choose k}G_{A,k}(x).                               \tag{6}
$$

Equivalently, on the dual side give $A^{d-k}$ the norm dual to $\sqrt{G_{A,k}}$ under $I$. Then

$$
 \left\|\sum_\alpha i_{W_\alpha}v_\alpha\right\|_{G_{A,k}^\vee}^2
  \le {d-k\choose k}\sum_\alpha G_{A_{W_\alpha},k}(v_\alpha).        \tag{7}
$$

This follows by Cauchy–Schwarz in the middle-degree quotients and (6). In particular, when $d=4,k=1$, a single $W=\alpha\beta$ gives precisely Zeng's Lemma 3.3 with $3$ in place of $25$. The binomial coefficient in (6) and (7) is an upper bound. Sharpness of (1) and (5) does not by itself prove sharpness of (6) or (7).

For the analogue of Zeng's inequality in a Poincaré duality algebra with degree-zero space of dimension one, take $d=2r$ and $p\in A^r$. In the unweighted norm on $A^{r-1}$, duality and Lefschetz decomposition give

$$
 (-1)^r I(p,p)+\|Lp\|_{G_{A,r-1}^\vee}^2=
 \|p_0\|^2+2\sum_{j\ge2,\ j\ \mathrm{even}}\|L^j p_j\|^2,\qquad
 p=\sum_jL^j p_j.                                                  \tag{8}
$$

Indeed, $Lp=L^2\sum_{j\ge1}L^{j-1}p_j$, and $L^2$ is an isometry between the unweighted norm and its Poincaré dual because the primitive signs have absolute value one. Given any expression

$$
           Lp=\sum_{i=1}^N Z_i U_i x_i,
 \qquad 0\preceq Z_i,U_i\preceq L,\qquad x_i\in A^{r-1},
$$

one can estimate the left side in (8) from above by

$$
 (-1)^r I(p,p)+{r+1\choose2}
 \left(\sum_i\sqrt{G_{A_{Z_i U_i},r-1}(p_{Z_i U_i} x_i)}\right)^2. \tag{9}
$$

In particular (9) is nonnegative. For even $r$ in an algebra it is at least $2\deg(pL^r)^2/\deg(L^{2r})$, by retaining the scalar component. If the summands come from one tree of decompositions, replace the square of the sum by the sum of squares as in (7). When $r=2$ the quotient norm in (9) is exactly

$$
     2\frac{\deg(Z_i U_i L x_i)^2}{\deg(Z_i U_i L^2)}
                       -\deg(Z_i U_i x_i^2)
$$

for nonzero cuts. Zero cuts contribute zero. For general $r$ the quotient norm can involve lower primitive components of $x_i$. The following version is computable solely from intersections of specified divisors.

If $Lp=\sum_i c_i W_i$ where each $W_i$ is a product of $r+1$ nef divisors individually at most $L$, apply (5) to degree-zero vectors and use $\|1\|_{A_{W_i}}^2=\deg(W_i L^{r-1})/(r-1)!$. Also $\|Lp\|_{G^\vee}^2\le\|Lp\|_A^2/2$, by the weight bound on $A^{r-1}$ and Hodge duality. Hence

$$
 (-1)^r\deg(p^2)+{r+1\choose 2}
  \left(\sum_i|c_i|\sqrt{\deg(W_i L^{r-1})}\right)^2\ge0.            \tag{10}
$$

If the $W_i$ are leaves of the same tree, even

$$
 (-1)^r\deg(p^2)+{r+1\choose 2}
  \sum_i |c_i|^2 \deg(W_i L^{r-1})\ge0.                            \tag{11}
$$

Both expressions dominate the full right hand side of (8). For even $r$ this includes the scalar lower bound. Unlike (9), (10) and (11) use only the displayed intersection numbers.

## Optimal constant for Zeng's Lemma 3.3

**Theorem 2.** In dimension four, in a Poincaré duality algebra satisfying the Kähler package with $0\preceq\alpha,\beta\preceq L$, using Zeng's norm, the best possible constant in place of $25$ in Lemma 3.3 is

$$
                            \lambda_*=(3+\sqrt5)/2.
$$

The same constant is optimal in his Theorem 1.1, even with its polynomial identity and strictly positive denominators.

**Proof.** By duality it is enough to find the best constant for

$$
          G_{\alpha\beta,L}(x,x)\le\lambda_* G_{L^2,L}(x,x).
$$

Indeed, with $B=A_{\alpha\beta}$, the pushforward is the transpose of the quotient map for the intersection pairings, and the pairing on $B^1$ identifies the norm $G_{\alpha\beta,L}$ with its dual isometrically. In the notation of (9), $G_{W,L}(x,x)=2\deg(WLx)^2/\deg(WL^2)-\deg(Wx^2)$ for a nonzero product $W$, and zero for a zero product. The pushforward bound and the triangle inequality in (8) prove the upper bound in the polynomial formulation, after descending by the extra ample factors in higher dimensions. Normalize $\deg L^4=1$. By scaling we test $x=tL+y$, where $\deg L^3 y=0$ and $-\deg L^2 y^2=1$. Pure multiples of $L$ cause no difficulty.

Use the four products $W_j$ from the choices $(\alpha,L-\alpha)\times(\beta,L-\beta)$, writing

$$
 c_j=\deg W_j L^2,\quad b_j=\deg W_j L y,\qquad
 K_j=b_j^2/c_j-\deg W_j y^2.
$$

Discard zero cuts. The remaining $c_j$ are positive and $K_j\ge0$, by the Hodge index theorem in the surface quotients. The sums of $c_j,b_j,\deg W_j y^2$ are $1,0,-1$, respectively. Apply (5) with $k=1,s=2$ to $y$, whose squared Hodge norm equals $1/2$. This gives

$$
  1+2\sum_j b_j^2/c_j=\sum_j G_{W_j,L}(y,y)\le 3.
$$

Consequently $\sum_j K_j\le2$. For $W=\alpha\beta$ omit the index. Cauchy–Schwarz on the complementary cuts gives $b^2/c\le1-c$, also valid at $c=1$ by the zero sum.

The other bound is the key. Use (5) in the opposite direction with $k=0,s=2$ and input the unit class of the cut $A_W$. Then

$$
                   \|W\|_A^2\le 2\|1\|_{A_W}^2=c.
$$

The vector $Ly$ is a unit vector in the negative-sign summand $L P_A^1$ of middle degree. Hence

$$
       2 b^2\le \|W\|_A^2-\deg W^2\le c,
$$

the last inequality using nefness. Put $q=b^2/c$. Thus $q\le\min(1/2,1-c)$. We get

$$
 G_{W,L}(tL+y,tL+y)=ct^2+2bt+q+K
   \le (t,1)\begin{pmatrix}c&b\\b&2+q\end{pmatrix}\binom{t}{1}.
$$

This matrix has trace $2+c+q$ and determinant $2c$. Its larger eigenvalue increases with $q$ at fixed $c$. For $c\le1/2$ take $q=1/2$, giving a larger eigenvalue increasing with $c$ since it is at least two and its derivative is $(\lambda-2)/(2\lambda-\mathrm{trace})$. For $c\ge1/2$ take $q=1-c$, giving fixed trace three and increasing determinant. The maximum is therefore at $c=1/2$ and is $\lambda_*$.

For equality take $A=\mathbb R[a,b]/(a^2,b^4)$, $\deg(ab^3)=1$, the real diagonal cohomology algebra of $\mathbf P^1\times\mathbf P^3$, with $L=a+b$ and $\alpha=\beta=b$. Before common normalization, the two Gram matrices in the basis $(a,b)$ are

$$
  G_{L^2,L}=\begin{pmatrix}1/2&1/2\\1/2&5/2\end{pmatrix},
  \qquad G_{b^2,L}=\begin{pmatrix}1&0\\0&1\end{pmatrix}.
$$

The smaller eigenvalue of the first matrix is $(3-\sqrt5)/2$, yielding the stated quotient. If the two factors must be ample, approximate $b$ by $b+\epsilon a$ as $\epsilon\downarrow0$. If strict order is required as well, use $(1-\epsilon)b+\epsilon a$.

**Sharpness in the polynomial formulation.** In independent variables $X,Y$, take

$$
 H=X+Y,\quad V=uX+vY,\quad P=vY^2+(u-v)XY,
 \qquad HP=Y^2 V+X^2 (u-v)Y.
$$

Map $X,Y$ to $a,b$ in the preceding algebra. At this limiting evaluation the second product vanishes. The deficit in Zeng's inequality before the error term is

$$
 \frac{2\deg(P L^2)^2}{\deg L^4}-\deg(P^2)
  =\frac{(u+v)^2}{2}-2v(u-v)=\tfrac12(u^2-2uv+5v^2).
$$

The squared cost of the first term is $G_{b^2,L}(V,V)=u^2+v^2$. Taking $(u,v)=(1,-2-\sqrt5)$ gives ratio $\lambda_*$.

To enforce the positive denominator at the second product, send $X\mapsto a+\epsilon b$, $Y\mapsto b+\epsilon a$, leaving the polynomial identity unchanged. The images of $X,Y$ and both complements are ample. The transformed $H$ equals $(1+\epsilon)L$. The second denominator has order $\epsilon$, because $(a+\epsilon b)^2=2\epsilon ab+\epsilon^2 b^2$. The numerator in the fraction of the second squared cost has order at least $\epsilon^2$, and the other summand is $O(\epsilon)$. The second square root tends to zero and the ratio approaches $\lambda_*$. Thus every smaller constant fails under the original hypotheses.

## Related work and scope

For earlier Hodge star variation formulas see [Xu Wang, Theorem 1.3](https://arxiv.org/abs/1612.02182). The algebraic proof above derives the identity it uses from Lefschetz decomposition. The descent of the polarized structure is an input. The simultaneous bounds and the optimization for Zeng's convention are the results proposed here. The estimates involving quotient norms require the indicated quotient metrics. Equations (10) and (11) use only intersection numbers once the stated relation is available. The [enlargement argument](enlargement.md) treats a separate question about partial Hodge–Riemann relations.
