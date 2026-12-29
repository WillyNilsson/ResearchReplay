# Arbitrary rapidities in a sector

Use sa7 §§3–4 and 7 for the finite normalizations, and use [the homogeneous comparison](pfaffian.md) and [the deficit calculation](deficit.md). Write $d_0=1/\sqrt2,\ \nu=8/3,\ \lambda=\pi/8$. The number $m$ of sites is even. For real $z_j$ in an interval of length $2\lambda$ take

$$
Z_j=e^{2iz_j},\qquad u_j=e^{i\nu z_j},\qquad
 A=\sum_j u_j=r e^{i\theta},
$$

where $\theta$ is lifted into the interval containing the arguments $\nu z_j$. In particular $r\ge m/2$. Put

$$
H_{jk}=\frac{Z_k^2-Z_j^2}{Z_j^2+2d_0Z_jZ_k+Z_k^2},\qquad
 J=Z^\top H^{-1}\mathbf1,\qquad
 D=p_m(Z_1,\ldots,Z_m)e^{-i(m-1)\sum z_j}.
$$

Coalescing evaluations are by continuity. Define

$$
b(t)=\frac{(\cos(2t)+d_0)\tan(\nu t/2)}{\sin t},
 \qquad b(0)=\tfrac43(1+d_0).
$$

With the positive constants $D_0$ and $C_{\rm pf}$ respectively in (1) of the deficit and normalization arguments,

$$
\boxed{
 \begin{split}
 J&=D_0\,r^{3/4} e^{3i\theta/4}(1+o(1)),\\
 \frac{D^2}{(2/3)^m\prod_{j<k}b(z_j-z_k)^2}
   &= C_{\rm pf}(2r)^{5/24}(1+o(1)).
 \end{split}}                                                         \tag{1}
$$

The errors are uniform in the lists. The square root for $D$ is positive for large $m$ by continuity from homogeneity. Indeed the centered $D$ is real by inversion, and all factors $b$ are positive. More quantitatively, after removal of $\theta$, replacing the normalized determinant and $J$ by the homogeneous ones of nearest even size to $r$ only incurs a relative $O(1/r)$ error.


## Reduction to a localized multiplier

Shifting all $z_j$ by $-\theta/\nu$ leaves the centered Pfaffian unchanged and removes the factor $e^{3i\theta/4}$ from $J$. We do so for now. Assume first that the nodes are distinct and that $H$ is invertible. Let $q=e^{2i\lambda}$ and $\mathscr C_{jk}=1/(Z_j+qZ_k)$. Then

$$
\mathscr C^\top+q\mathscr C=(H+\mathbf1\mathbf1^\top)\operatorname{diag}(Z)^{-1}
$$

and its inverse pairing with constant vectors is $J$ since $H$ is skew. The secant transform with row argument $\Delta=z_j-z_k$ gives its entries as

$$
e^{-i(z_j+z_k)}\int_\mathbb R e^{\Delta t}
   \frac{\cosh(\lambda t-i\lambda)}{2\cosh(4\lambda t)}\,dt .
$$

Shift to $t=\nu(v-i/8)$ without crossing a pole. Define

$$
s(v)=\frac{2\cosh(\pi v)\cosh(\pi v/3-i\pi/6)}
                     {\cosh(4\pi v/3-i\pi/6)},\quad
 \phi_j(v)=\frac{u_j^{-1/2-iv}}{\sqrt{2\cosh(\pi v)}},\qquad
 \xi_j(v)=\frac{u_j^{-1/2+iv}}{\sqrt{2\cosh(\pi v)}} .
$$

Use the lifted powers throughout. When a single $\phi_j,\xi_j$ grows at infinity, it is the paired integrals below that are used. They converge since the angular spread is at most $2\pi/3<\pi$. For the matrices

$$
C_{jk}=\int\phi_j(v)\xi_k(v)\,dv=\frac{1}{u_j+u_k},\qquad
 V_{jk}=\int\phi_j(v)s(v)\xi_k(v)\,dv
$$

direct substitution gives

$$
\mathscr C^\top+q\mathscr C=\tfrac43 V\operatorname{diag}(u^{1/4}),
 \quad J=\tfrac34 (u^{-1/4})^\top V^{-1}\mathbf1 .
$$


Also

$$
\frac{D^2}{(2/3)^m\prod_{j<k}b(z_j-z_k)^2}=\det V/\det C .      \tag{2}
$$

Indeed replacing $s$ by one gives the Cauchy determinant $(2/3)^m\prod_{j<k}[-\tan^2(\nu(z_j-z_k)/2)]$ after removing row and column factors $e^{-i(z_j+z_k)}$ and the phase of the contour shift (a ratio of row and column phases). The squared Pfaffian prefactor, centered, contributes $-(\cos(2\Delta)+d_0)^2/\sin^2\Delta$ per pair.

Write $s-1=l h$ where $l=\sqrt{|s-1|}$ and $h=(s-1)/l$, extended by zero. Both factors are $O(e^{-\pi |v|/3})$. Write $F$ for the matrix of row functions $\phi_j h$, and $G$ for the column functions $l\xi_j$. These are square integrable even at the largest centered angle $2\pi/3$. Thus

$$
V=C+FG,\qquad K=GC^{-1}F,\quad
 \det V/\det C=\det(I+K).
$$

To evaluate $J$, the inverse identity gives

$$
\tfrac43 J=c-B(I+K)^{-1}a,\quad
 c=(u^{-1/4})^\top C^{-1}\mathbf1,\quad
 B=(u^{-1/4})^\top C^{-1}F,\qquad a=GC^{-1}\mathbf1 .                 \tag{3}
$$

The kernel pairing in these expressions is bilinear.

## A Mellin comparison

Let $M$ be even with $|M-r|\le1$, and subscript 0 denote the homogeneous list of $M$ nodes at one. With $d(x)_j=1/(x+u_j)$, the Cauchy determinant formula or rational interpolation gives

$$
d(x)^\top C^{-1}d(y)=\frac{1-R(x)R(y)}{x+y},
 \qquad R(x)=\prod_j\frac{x-u_j}{x+u_j}.
$$

In fact the pole at $-y$ on the right is removable and the two sides coincide at every $x=u_j$. Sending $y\to\infty$ after multiplying by $y$ gives $d(x)^\top C^{-1}\mathbf1=1-R(x)$.


Take $X=x+i\sigma$ with $|\sigma|\le0.55$, slightly larger than $\pi/6$. The functions $R(e^X)$ are pole-free in this strip. Uniformly there

$$
|R(e^X)|+|R_0(e^X)|\le 2 e^{-c_1 m e^{-|x|}},\qquad
 |R(e^X)-R_0(e^X)|\le C(e^{-|x|}+m e^{-3|x|})e^{-c_2 m e^{-|x|}} .     \tag{4}
$$

To see the first bound, let $t=\operatorname{sech}x$ and $y_j=\cos(\arg u_j-\sigma)$. Then
$-\log|R(e^X)|=\sum_j\operatorname{atanh}(t y_j)$.
Each $y_j\ge-0.9$, and their mean is $r\cos\sigma/m>0.42$. For $-0.9\le y\le1$ and $0\le t\le1$,
$\operatorname{atanh}(ty)\ge t[y-0.31(1-y)]$. For negative $y$ this follows by the power series and $(\operatorname{atanh}(0.9)-0.9)/1.9<0.31$, since $(\operatorname{atanh}u-u)/(1+u)$ increases on $[0,1)$. This proves the bound, including at a zero by continuity. For $|x|\ge1$ the logarithmic expansion on either end has first term $-2r e^{-\operatorname{sgn}(x) X}$ since $\sum u_j=\sum u_j^{-1}=r$. The constant sign at the negative end is positive by parity. Higher terms are $O(m e^{-3|x|})$. Compare this with $R_0$ by integrating the exponential along the line segment of the two logarithms. For bounded $|x|$ use the first bound. In particular

$$
\int_\mathbb R e^{\gamma x}|R(e^X)-R_0(e^X)|\,dx
         \le C_\gamma m^{|\gamma|-1},\qquad |\gamma|<1.                \tag{5}
$$


Use the Mellin identity $u^{-b}=(\sin\pi b)/\pi\int_0^\infty x^{-b}d(x)\,dx$ componentwise, for $0<\Re b<1$. With $x=e^X,\ y=e^Y$, the kernel $K(v,w)$ is

$$
\frac{l(v)h(w)\sqrt{\cosh(\pi v)\cosh(\pi w)}}{2\pi^2}
 \iint e^{ivX-iwY}\frac{1-R(e^X)R(e^Y)}
                          {2\cosh((X-Y)/2)}\,dX\,dY .                  \tag{6}
$$

These integrals and those below are initially along the real axes, and the analogous formulas with subscript 0 use coalescence. We obtain

$$
\|K-K_0\|_1=O(m^{-1}),\quad
 \|a-a_0\|_2=O(m^{-1/2}),\quad
 \|B-B_0\|_2=O(m^{-3/4}),\quad
 |c-c_0|=O(m^{-1/4}),                                                  \tag{7}
$$

where the first norm is trace norm.

For (6) take the difference and split by the two frequency signs. Shift $X$ to imaginary part $0.55\operatorname{sgn}v$ and $Y$ to $-0.55\operatorname{sgn}w$. No pole intervenes and all boundary tails vanish by (4) and the decay of the hyperbolic factor. For each fixed $X,Y$ the remaining $v,w$ factors are a rank-one kernel of bounded trace norm, since $0.55>\pi/6$. The hyperbolic denominator gives exponential decay in the difference of the real parts. Expand the difference of products, bound each unaltered factor by one and use (5) with $\gamma=0$ for the other. This gives the first estimate in (7).


For $B$ replace the first power $b=1/2-iv$ by $1/4$ and omit the first normalization $l(v)/\sqrt{2\cosh(\pi v)}$. This replaces the first frequency factor by $e^{X/4}$ with a constant multiple. The hyperbolic factor absorbs the difference between weights on either variable and (5) with $\gamma=1/4$ gives the bound. For $a,c$, use $1-R$ from the single Cauchy identity. The remaining factors in the integral are respectively $e^{X/2+ivX}$ times a multiple of $l(v)\sqrt{\cosh(\pi v)}$, and a constant times $e^{3X/4}$. Applying (5) proves the remaining two bounds. The formulas also justify continuation to collisions. Dominated convergence along the same shifted contours works for fixed $m$, using the integrable differences to the fixed comparison list. All pole-free strip and decay bounds have a small strict margin, so one can also take limits from a neighborhood of the allowed lists.

## Inverses and conclusion

For the homogeneous list $K_0=lP^{(M)}h$ where $P^{(M)}$ is the polynomial projection of [the homogeneous argument](pfaffian.md). This follows by replacing the two exponential bases by divided differences, which give polynomial bases in the limit. In fact for the column basis $\xi$ the functions are polynomial multiples of $1/\sqrt{2\cosh(\pi v)}$, and the row basis gives the same span. Consequently $(I+K_0)^{-1}$ is uniformly bounded, since the compressed multiplier $P^{(M)}sP^{(M)}$ on its range is uniformly accretive. Use
$(I+K_0)^{-1}=I-l(P^{(M)}sP^{(M)}|_{\rm ran})^{-1}P^{(M)}h$.
It follows from (7) that the inverses for $K$ exist for large $m$ and differ by $O(m^{-1})$ in norm, and that
$\det(I+K)/\det(I+K_0)=1+O(m^{-1})$.


Finally $\|a_0\|_2=O(m^{1/2})$ and $\|B_0\|_2=O(m^{1/4})$. Indeed before dividing the row and column polynomials by $\sqrt{2\cosh(\pi v)}$, the vectors $\mathbf1$ and $u^{-1/4}$ are precisely their evaluations at $i/2$ and $-i/4$. Thus the bounds follow from the polynomial evaluation norm of [the deficit calculation](deficit.md), with harmless constants from $l,h$ and the factor two in the weight. The endpoint $i/2$ is immediate from the generating function, with $p_j(i/2)=i^j$. Using (7) in (3) therefore changes $J$ from its homogeneous value by $O(m^{-1/4})$ after centering. Restoring the common phase and using (2) proves (1).

In particular, for two angular blocks at $0,\delta$ containing $2k,2n$ sites, respectively, the asymptotic for $J$ is

$$
J\sim D_0(2k+2n e^{i\nu\delta})^{3/4}
$$

on the branch from $\delta=0$. There is no need to have equal block sizes or a rational angle.
