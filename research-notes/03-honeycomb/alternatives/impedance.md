# A chiral impedance criterion for identification

Reduction. The inequality in §2 remains an open step. The reduction uses flat boundary estimates and the F. and M. Riesz theorem to handle arbitrary polygon corners.

## 1. Boundary averaging

Let a triangular grid disk approximate a fixed Jordan polygon in triangular directions at mesh $R^{-1}$. For simplicity use lattice polygons scaled by integer factors, and then translations, rotations by lattice angles, and a common change of length unit. Use at least one straight supporting edge $I$ lying in the real axis with the polygon above it. In this note a disk contains all small triangles of its polygon. Boundary edges are called ports, indexed counterclockwise, of length $R^{-1}$, with midpoint $x_j$. Write $h_{ij}$ for the critical weight of paths between two ports and take it to be zero on the diagonal. Set

$$
t=3/8,\quad p=2-2t=5/4,\quad
 H_{ij}=\exp(it W_{ij})h_{ij},\qquad M=I-H.
$$

$W$ is total turning from the inward direction at the start to the outgoing direction at the end. Thus for $j>i$, $W_{ij}=\theta_j-\theta_i-\pi$, with $\theta$ the lifted tangent angles along the polygon. Reverse the sign below the diagonal. Then $M$ is Hermitian and $M1=0$ by the boundary identity. For a polynomial $f$ in one complex variable let $f_j$ be its mean on port $j$.

We claim that the following estimate would suffice to identify all critical chord masses between distinct points on the open supporting side, assuming the geometric estimates below. Here $J\Subset I^\circ$ is any compact subinterval.

$$
\left\|(M f)_{J}\right\|_2=o(R^{1/4}).                              \tag{1}
$$

In fact it suffices to have $R^{-3/4}\sum_{x_i\in J}\psi(x_i)(M f)_i\to0$ for smooth compactly supported tests on the open side. This follows from (1) by Cauchy–Schwarz.

## 2. A possible sufficient matrix inequality

Define $D$ on port vectors by $(Df)_i=f_i-f_{i+1}$ at the corner just after port $i$, indices cyclic. Write $\omega=e^{2\pi i/3}$. Assemble at all grid vertices the sum of the Hermitian matrices

$$
\tfrac12 v v^*,\qquad v=(1,\omega,\omega^2)^T
$$

on the vertices of each elementary triangle in counterclockwise order. Minimize this form over interior values for fixed boundary values. Denote the boundary form by $G$. To see its kernel, on the first triangle the null condition gives a constant plus an antianalytic affine function, and these agree across edges because they agree at two points. More precisely this shows there is one further null direction on a nontrivial disk, the boundary values of $\bar z$. Thus throughout this section $G$ has **both** null directions. There is no null vector with zero boundary values so the interior Schur complement exists.

Suppose $M$ is positive semidefinite with kernel exactly the constants. Use daggers for Moore–Penrose inverses. A sufficient condition for (1) is

$$
D M^\dagger D^* \ \ge\ c_R G,\qquad c_R^{-1}=o(R^{1/2}).       \tag{2}
$$

In finite experiments we see the substantially stronger inequality
$D M^\dagger D^*-\tfrac12 D D^*\ge\tfrac34 G$. This has not been proved. A single triangle gives an upper bound about $0.75242$ for the factor in this stronger version.

Here is the proof of sufficiency. Write $e_1,e_2,e_3$ for the oriented sides around one triangle. For the edge means $f_{e_j}$, $\sum e_j f_{e_j}=0$ by Cauchy's theorem. Thus the vector of the three clockwise differences “incoming minus outgoing” at its vertices is a multiple of $v$. Its size is $O_f(R^{-1})$. Summing those vectors cancels all contributions from internal edges and gives $Df$ on the boundary. By testing against the minimizing extension of boundary data $u$ and using Cauchy–Schwarz over the triangles we obtain

$$
|u^*Df|^2\le C_f\, u^*G u .
$$

On the quotient by constants $D$ is invertible. Therefore
$f^* M f \le C_f/c_R$ follows by duality in (2). The principal block $M_{JJ}$ has norm $O(1)$, since on the supporting side $h_{ij}\le C(1+|i-j|)^{-p}$ by comparison to half-plane arches. Now Cauchy–Schwarz in the form of $M$ proves (1).


## 3. Corners need no estimate on the mass from a sharp tip

Assume the fixed-separated flat-port upper bounds, continuity under shifts of the endpoints on those portions, and the half-plane amplitude and diameter tail of deformation/profile.md. These give
$h_{ij}\le C R^{-p}$ uniformly between $J$ and fixed compact portions of open sides separated from $J$. On $I$ itself use the summable half-plane bound in §2. By subsequences, on separated compact flat pairs choose the locally uniform limits $k(x,y)$ of $R^p h_{ij}$, for $x\in I^\circ$.

Consider the nonnegative measures

$$
\mu_R=R^{-3/4}\sum_{x_i\in J,j} |x_j-x_i| h_{ij}
                      \delta_{(x_i,x_j)}.
$$

Their masses over targets within distance $d$ of the source are $O(d^{2-p})$ by the half-plane bound, for small fixed $d$. Away from this diagonal and away from corners the mass is bounded by the flat estimates. For the remaining mass use differences $f(x_j)-f(x_i)$, since $M1=0$. By telescoping powers with coefficients depending on $x_i$, the difference can be replaced by $(x_j-x_i)Q(x_j)$ for any polynomial $Q$, with arbitrary smooth source multiplier. Each replacement of edge means by midpoint values costs a pointwise error $O(R^{-2})$ in the difference, which we absorb below.

Take a nonnegative multiplier equal to one on $J$, supported in a slightly larger compact open-side interval. For each corner $c$, take the Lagrange polynomial $Q$ equal to one there and zero at all other corners. On the two incident sides near $c$, the phases of
$e^{itW_{ij}}(x_j-x_i)Q(x_j)$
differ by at most $t\pi+o(1)$ at each fixed $x_i$, because the exterior turn has absolute value less than $\pi$. Their limiting central phase is smooth in $x_i$. Compensate for it by a unit-modulus source factor in the test. Taking real parts bounds below by a uniform positive constant times $|x_j-x_i|$ there, and at other corners costs at most $O(d)$ times the same weight for neighborhoods of radius $d$. Add the tests over the corners with the same nonnegative multiplier and fix $d$ sufficiently small. The midpoint errors cost $O(R^{-2})$ times the weighted total away from the diagonal, absorbable by the same estimate, and over the side near the diagonal are $O(R^{-2}R^{1/4})$ by summability. This proves local boundedness.

Consequently any subsequential weak limit of the phased measures with weights $R^{-3/4} e^{itW_{ij}}(x_j-x_i)h_{ij}$, locally on $I^\circ$ in the source, integrates to zero against $\psi(x)Q(y)$. Its absolutely continuous part off the corners is

$$
e^{itW(x,y)}(y-x) k(x,y)\,dx\,|dy|.             \tag{3}
$$

The diagonal has zero mass. A possible remaining measure is supported on the finitely many corners in the target variable. By Lebesgue decomposition of those finitely many coefficient measures in $x$, for almost every $x$ the measure (3) in $y$ together with possible corner atoms annihilates all polynomials. It suffices to take monomials, a countable family.


## 4. A real positive boundary quotient

Fix such a source $x$. Let $g:\mathbb D\to D$ be a conformal map with $g(1)=x$, using disk coordinate $w$. The boundary homeomorphism pulls the annihilating measure back to a measure annihilating all polynomials in $w$, since the polynomials in $y$ approximate powers of $g^{-1}$ uniformly on the closure by Mergelyan. The F. and M. Riesz theorem gives density $F(w)\,dw$ for $F\in H^1(\mathbb D)$, in positive orientation, hence no atoms.

Define the comparison kernel by

$$
k_0(g(1),g(w)) =
           |g'(1)g'(w)|^{-p/2}|1-w|^{-p}.
$$

Its density as in (3), relative to $dw$, is

$$
F_0(w)=C_x\,(g(w)-x)\,(1-w)^{-p}g'(w)^t                     \tag{4}
$$

for a fixed nonzero constant $C_x$. In fact with $w=e^{i\theta}$, $0<\theta<2\pi$, the phase $e^{it(\theta-\pi)}|1-w|^{-p}=-w(1-w)^{-p}$. The change of tangent supplies the phase of $g'(w)^t/g'(1)^t$. The factor $|g'(w)|^{1-p/2}=|g'(w)|^t$ from arclength supplies its modulus. All powers use analytic branches inside the disk.

Now $1/F_0\in H^2$. At the source the reciprocal vanishes like $|1-w|^{p-1}$, and at a corner of interior angle $\alpha\pi$ its worst singularity is $|w-w_c|^{-t(\alpha-1)}$ with $t(\alpha-1)<1/2$, by Schwarz–Christoffel. There are no interior zeros of (4). Therefore $F/F_0\in H^{2/3}$ and its boundary values $k/k_0$ are real nonnegative. It must be constant. Indeed for a nonzero quotient take its inner-outer factorization $I A^2$ with $A\in H^{4/3}$ outer. Then $I A=\bar A$ almost everywhere on the boundary, forcing $A$ and $I$ constant by Fourier support. This proves $k(x,y)=C(x)k_0(x,y)$.

## 5. Normalization and scope

For $x,y$ on a compact interior subinterval of the supporting side and close, the full half-plane bound and a half-disk contained in the polygon give

$$
C_h |x-y|^{-p}-C \ \le\ k(x,y)\ \le\ C_h |x-y|^{-p}.
$$

Use the pointwise diameter tail in deformation/profile.md §3 on the arches lost outside that disk. Since $|x-y|^p k_0(x,y)\to1$, this fixes $C(x)=C_h$. Continuity extends the answer to every separated pair in the open supporting side and removes the choice of subsequence. This would give all fixed polygonal avoidance ratios on the supporting side. Polygonal approximation and the determining avoidance argument of continuum/trace.md would then identify the chord with both ends on that line, first in the upper half-plane and then in its subdomains. For an extension to other orientations of the marked patches one can use the same proof at a nonsupporting flat source given the analogous local diameter bound. Only (1) or its weak version is required for the conditional identification. No proof of (1) or (2) in general has been obtained.
