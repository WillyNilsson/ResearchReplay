# Angular profile and asymptotic amplitude for strip moments

Working proof, 29 December 2026. Definitions of $p_n,m(X)$ as in OpenAI, *Critical strip-crossing mass on the honeycomb lattice* (sa10), especially (18), (28)–(29), §5. This note uses the finite polynomial identities. It does not identify a curve limit.

Let $\lambda=\pi/8$, $C=\cos\lambda$, $c=\cos(3\lambda)$, $\eta=\sqrt2-1$, $s=4/3$. For any physical list $X=(a_i)_{i=1}^n$, $a_i=\cos v_i,\ 0\le v_i\le\lambda$, put

$$
V(a)=\cos(s\arccos a),\qquad W=W(X)=\sum_{i=1}^n V(a_i)/V(C).
$$

Here $V$ is the branch holomorphic on $\mathbb C\setminus(-\infty,-1]$ positive for $a>1$. This normalization gives $V(C)=\sqrt3/2$, $V(c)=0$, $V(\cos(2u-3\lambda))=\sin(8u/3)$ on $0\le u\le3\lambda$.

**Claim.** There is an absolute $L>0$ such that uniformly over the lists above as $n\to\infty$,

$$
m(X)=L W^{3/4}+o(W^{3/4}),\qquad
 m(X,a)-m(X)=\frac{3L}{4} W^{-1/4}\frac{V(a)}{V(C)} + o(W^{-1/4}).
$$

The second statement is locally uniform in the indicated slit plane including derivatives, with $m$ interpreted by rational continuation. For a homogeneous strip, using the separate identity
$B_n=2\sin^2(3\lambda)\,\partial_a m(C^n,a)|_{a=c}$
from the adjacent-pair argument in the project note (the derivative here is the newly added row),

$$
B_n\sim \frac{4L\sin(3\lambda)}{\sqrt3}\, n^{-1/4},\qquad
 \frac{2\sin(3\lambda)m_n}{(\sqrt3/2)n B_n}\longrightarrow1.
$$

Indeed $V'(c)=s/\sin(3\lambda)$.

## The two polynomials

For $\sigma\in\{0,1\}$, let $T_\sigma$ be the multiset with entry $C$, another entry $c$ if $\sigma=1$, and one triple

$$
\cos v_i,\quad\cos(v_i-2\lambda),\quad\cos(v_i+2\lambda)
$$

for each site. All entries are in $[c,1]$ and

$$
M_\sigma=\sum_{a\in T_\sigma} a=C+\sigma c+\eta^{-1}\sum_i a_i.
$$

For generic lists let $g_\sigma$ be the monic degree $n$ polynomial for which $Q_\sigma(b)=g_\sigma(b)\prod_{a\in T_\sigma}(b-a)$ has no $b^3P_3(h)$ component for $h=b^2(1-b^2)$. The formulas are

$$
g_0(b)=\frac{p_{n+1}(X,b)}{p_n(X)},\qquad
 m(X,b)-m(X)=(1-\eta)(b-c)g_1(b)/g_0(b). \tag{2}
$$

For generic lists the first follows from sa10. For the second, adjoining a spectator $z$ and sending it to infinity gives, using symmetry and (29),

$$
g_{X,z}(b)=g_0(b)\left[z+\frac{b-(m(X,b)-m(X))}{\eta}+O(z^{-1})\right].
$$

The new triple factor equals $(b-z)(b^2-\sqrt2 bz+z^2-1/2)=-z^3+\eta^{-1}b z^2+O(z)$. The coefficient of $z^3$ in the full new $Q$ therefore shows that $Q_0(b)(m(X,b)-m(X))$ has the missing harmonic. The product $g_0(b)(m(X,b)-m(X))$ is polynomial of degree $n+1$ and leading coefficient $1-\eta$, by the same expansion and the monicity of $g_{X,z}$. It vanishes at $c$ by flat deletion.

The phase construction of zero.md applies to these polynomials and gives simple roots $-b_{\sigma,j}$ with $1<b_{\sigma,1}<\cdots<b_{\sigma,n}$, $\sum_j b_{\sigma,j}<M_\sigma$. Here are all changes needed to that construction.

* Use $M_\sigma$ and the factors in $T_\sigma$ in the fixed point. The trial ratio is now allowed to vanish at $t=0$ if an entry is one. Its upper bound uses the pairing of the complementary entries $\cos(v_i\pm2\lambda)$, whose squares sum to one. Each remaining entry $\ge C$ works individually, and the extra $c$ pairs with the initial $C$. In fact each trial factor $b_j\ge b$ yields an additional ratio at most $2/e$, by $(1+x)e^{-x}\le 2/e$ for $x\ge1$.
* The phase

$$
\phi(t)=\sum_{a\in T_\sigma}\arctan(t/a)-\sum_j\arctan(t/b_{\sigma,j})
$$

has endpoint $(n+(1+\sigma)/2)\pi$. In the trial equation replace the sign by $(-1)^{n-j+\sigma}$, since $\Im Q_\sigma(it)=(-1)^{n+\sigma}|Q_\sigma(it)|\sin\phi(t)$. The missing component has degree at most $n-1$ in both cases.
* The equality-face contradiction in zero.md uses $d(y)=n+(1+\sigma)/2-\phi(\sinh y)/\pi$, $N(y)=\#\{j:y_j>y\}$, $y_j=\operatorname{arcosh} b_{\sigma,j}$, and $e=N-d$ extended oddly. Its derivative has atom $-(1+\sigma)$ at zero. The resonance numerator is $\sum_{a\in T_\sigma}\cos(s\arccos a)=V(C)+2\sum_i V(a_i)>0$, since $1+2\cos(2\lambda s)=2$. The monotonicity of the change-of-variable weight is unchanged even if $a=1$, using $b_j>1$ at a fixed point. For $\sigma=1$, the clipping thresholds for the staircase are at least $m+5/6$ for $m=n-j$. Its upper bound by the ordinary midpoint staircase makes the sign estimate immediate.

Nonsingularity of the $g_0$ system at homogeneous lists in sa10 proves generic nonsingularity by polynomial dependence. The $g_1$ system is then also nonsingular generically. Indeed any difference of two monic solutions has degree $\le n-1$ and, multiplied by $b-c$, would be a scalar multiple of $g_0$, impossible since $g_0(c)>0$. At possibly nongeneric physical lists define the chosen polynomials by continuation, without requiring uniqueness of the missing-harmonic condition there. Approximation by generic lists gives the formulas and phase solutions at all physical lists. More explicitly $p_n(X)\ne0$ by inducting on $n$, passing to the limit in $p_{n+1}(X,b)=p_n(X)g_0(b)$ along generic physical lists and using the product with $b_j\ge1$ at each new positive argument. Thus the rational coefficients are continuous there. Limits of the roots satisfy the fixed point, still with strict inequalities by the exclusion argument.

## Counting functions

In what follows a subscript $\sigma$ is implicit when appropriate. For $y>0$ retain $N,d,e$ above, now at the true fixed point. At index $m=n-j$ the threshold is

$$
d(y_j)=m+(1+\sigma)/2-(-1)^{m+\sigma}\alpha(y_j)/\pi,\qquad
 \alpha(y)=\arcsin\!\left[\frac{\tanh y}{2}\frac{Q(\cosh y)}{|Q(i\sinh y)|}\right]. \tag{3}
$$

We have $|e_0|\le2/3,\ |e_1|\le7/6$. All three functions $N,d,e$ are extended oddly. Let $K(y)=1/(2\pi\cosh y)$. The derivative identity from zero.md gives

$$
(I+K)*N=e+\tfrac{1+\sigma}{2}\operatorname{sgn}y
 +n(I+K)*\operatorname{sgn}y-\frac1\pi\sum_{a\in T_\sigma}\arctan(\sinh y/a). \tag{4}
$$

Convolution by $K$ has norm $1/2$ on bounded functions. The inverse of $I+K$ is $I-\mathcal R$, with nonnegative kernel of mass $1/3$

$$
\widehat{\mathcal R}(\xi)=\frac1{2\cosh(\pi\xi/2)+1},\qquad
 \mathcal R(y)=\frac2{\pi\sqrt3}\frac{\sinh(2y/3)}{\sinh(2y)}.
$$

This follows by Fourier inversion, or by integrating $\sinh(ay)/\sinh(by)$ against the exponential via residues. With $U_X=\sum_i U_{v_i}$, one obtains

$$
d(y)=U_X(y)+H_\sigma(y)-\mathcal R*e(y),\qquad
 U_v(y)=\int_y^\infty \nu_v(t)\,dt\quad(y>0),
$$


$$
\widehat\nu_v(\xi)=\frac{\cosh(v\xi)(1+2\cosh(2\lambda\xi))}
 {\cosh(4\lambda\xi)+1/2}.
 \tag{5}
$$

Indeed the derivative of the individual odd $U_v$ is $2\delta_0-\nu_v$ by the Fourier transform of $A_a$ in zero.md, and $\int\nu_v=2$. The remainder
$H_\sigma=(I-\mathcal R)*[(1+\sigma)\operatorname{sgn}y/2-(\arctan(\sinh y/C)+\sigma\arctan(\sinh y/c))/\pi]$
is bounded, smooth on $y>0$ with bounded first two right derivatives, and decays at infinity. Shifting the Fourier contour up by $2i$, crossing only the simple pole $is$ with inverse-transform coefficient $8\cos(sv)/(\pi\sqrt3)$, gives

$$
U_v(y)=\frac3\pi\frac{\cos(sv)}{V(C)} e^{-sy}+O(e^{-2y}),\quad y\ge1. \tag{6}
$$

This holds with up to two derivatives uniformly over the physical $v$, since the transformed kernels decay exponentially and uniformly on the shifted line.

Set $\tau=s^{-1}\log W$. Uniformly in the lists we now have

$$
N(y)=U_X(y)+O(1),\qquad
 y_{n-m}\le \tau-\tfrac1s\log(m+1)+O(1). \tag{7}
$$

For the latter bound when $y_j$ is large, use $|d(y_j)-U_X(y_j)|\le o(1)+2/9$ for $\sigma=0$ and $\le o(1)+7/18$ for $\sigma=1$. Both constants are smaller than the respective lowest possible threshold. For bounded $y_j$ the bound is automatic.

Two further estimates will be used. For a sufficiently large absolute $A$, uniformly on $0<y\le \tau-A$,

$$
N(y)\gtrsim n e^{-sy},\qquad -d'(y)\asymp n e^{-sy},\qquad |d''(y)|\lesssim n e^{-sy}. \tag{8}
$$

For $y$ above a sufficiently large fixed $Y$ these follow from (5)–(6) and bounded convolution derivatives. For smaller $y$, $N$ is decreasing and already has a linear lower bound at $Y$. The lower bound for $-d'$ follows from the strict gap
$\sum_{a\in T_\sigma} a[(t^2+a^2)^{-1}-(t^2+1)^{-1}]\gtrsim_Y n$, $t=\sinh y$, since at least one entry of each triple is at most $1/\sqrt2$. The remaining derivative bounds follow directly. By the trial ratio bound,
$\alpha(y)\lesssim (2/e)^{N(y)}$.

Consequently, for the centered discrepancies $\widetilde e_\sigma=N-d+\sigma/2$ on $y>0$, extended oddly, and any test $h$ with $|h|+|h'|\le1$ on an interval $I\subset (0,\tau-A)$,

$$
\left|\int_I h(y)\widetilde e_\sigma(y)\,dy\right|\lesssim e^{s\sup I}/n. \tag{9}
$$

To see this, without the $\alpha$ shifts this is the mean-zero nearest-integer sawtooth applied to $d-\sigma/2$. Integrate its bounded periodic primitive by parts, using (8) on $h/d'$. Each displaced threshold changes the sawtooth by one on a $d$-interval of length at most $C'(2/e)^m$. The sum of those lengths is bounded, so the same estimate holds.

## Limits at the right edge

Write $D_X=M_\sigma-\sum b_{\sigma,j}>0$. The equality

$$
\pi d(y)=\frac{D_X}{t}-\sum_{a\in T_\sigma}\psi(a/t)+\sum_j\psi(b_{\sigma,j}/t),\quad
 t=\sinh y,\quad \psi(r)=r-\arctan r
$$

shows $D_X=O(e^\tau)$ upon setting $y=\tau$, using (5)–(6) and $n/t^3=o(1)$. Extract any subsequence along which

$$
2e^{-\tau}D_X\longrightarrow D\ge0,\quad
 y_{n-m}-\tau\longrightarrow z_m\quad\text{for all }m\ge0 .
$$

This is possible by (5)–(7), which also give $z_m=-s^{-1}\log(m+1)+O(1)$ and $d(\tau+z)=(3/\pi)e^{-sz}+O(1)$ in the limit, uniformly in the size of the fixed $z$. The functions $d(\tau+z)$ and the log ratios in (3) converge locally uniformly to $d_\infty(z)$, $R(z)$ given by

$$
\pi d_\infty(z)=D e^{-z}+\sum_{m\ge0}\psi(r_m),\qquad
 -R(z)=D e^{-z}+\sum_{m\ge0}f(r_m),
$$


$$
r_m=e^{z_m-z},\qquad
 f(r)=r-\log\frac{1+r}{\sqrt{1+r^2}}. \tag{10}
$$

In fact the first expression follows from $\psi(r)=O(r^3)$ near zero. In the log ratio, each positive source contributes $-a/t+O(t^{-2})$, each trial factor contributes $\log[(1+b_j/t)/\sqrt{1+(b_j/t)^2}]+O(t^{-2})$. The errors sum to $o(1)$ and the series is dominated using $f(r)=O(r^2)$ near zero, $2/s>1$, and (7). The equations (3) hold in the limit with $\alpha_\infty=\arcsin(e^R/2)$. Since $d_\infty$ is strictly decreasing and successive thresholds have positive gaps, the $z_m$ are distinct. Write $N_\infty(z)=\#\{m:z_m>z\}$, the almost-everywhere limit of the shifted counting functions.

Here is the key comparison between any two limits for the same $\sigma$. Use $\delta$ to denote their difference. We have

$$
\delta d_\infty=-K*\delta N_\infty,\qquad
 \delta R(z)=\int G(w-z)\delta N_\infty(w)\,dw,\quad
 G(v)=\tfrac12\big[\tanh(v/2)-\tanh v\big]. \tag{11}
$$

Indeed $d-U_X=F_\sigma-K*(N-U_X)$ by (4), with $F_\sigma=(I+K)*H_\sigma$ tending to zero. The translated $U_X$ converge to the same $(3/\pi)e^{-sz}$ locally, and $|N-U_X|=O(1)$ uniformly on the whole line, so dominated convergence applies to the bounded difference. For the second formula add $\pi d_\infty$ to $R$ in (10). The derivative of $\psi(e^v)-f(e^v)$ is $G(v)-\pi K(v)$. Integrating by parts against the count and subtracting the first identity gives (11). The integral before the subtraction converges because the derivative is $O(e^{2v})$ at $-\infty$ and $s<2$.

In particular $N_\infty-(3/\pi)e^{-sz}$ is bounded everywhere, $\delta N_\infty$ is bounded and vanishes on a right half-line, and $\Delta_m=|z_m-z_m'|=O(1/(m+1))$. The latter follows by applying the uniform bound on $d_\infty-(3/\pi)e^{-sz}$ at both thresholds.

## Uniqueness of the edge limit

Fix two such limits for the same $\sigma$, write $P=\delta N_\infty$, and take $\epsilon>0$ small. Set

$$
E=-\int e^{\epsilon z}P(z)\delta d_\infty(z)\,dz.
$$

We have

$$
E\ge0,\qquad |\delta R(z)|\le \sqrt{2E}\,e^{-\epsilon z/2}. \tag{12}
$$

To see this, let $g=e^{\epsilon z/2}P$ (integrable and square integrable). By (11) and Plancherel, $E$ is the Fourier $L^2$ mass of $g$ with weight $\Re\widehat K(\xi+i\epsilon/2)>0$, using measure $d\xi/(2\pi)$. Indeed $\widehat K=1/(2\cosh(\pi\xi/2))$. Direct Fourier transformation of $G'$ gives

$$
\widehat G(\xi)=i\pi\tanh(\pi\xi/4)\widehat K(\xi).
$$

Cauchy–Schwarz bounds the second expression in (12) with constant squared

$$
\int\frac{|\widehat G(\xi+i\epsilon/2)|^2}
 {\Re\widehat K(\xi+i\epsilon/2)}\,\frac{d\xi}{2\pi}.
$$

The use of $G(w-z)$ instead of $G(z-w)$ contributes only a minus sign. At $\epsilon=0$ this integral is at most $\pi^2 K(0)=\pi/2$, and it varies continuously for $\epsilon$ near zero by uniform exponential tails. This proves (12).

For each individual solution (10),

$$
-d_\infty'\ge d_\infty,\qquad -R\ge\pi d_\infty,\qquad
 0\le R'\le 2(-R).
$$

In fact $r\psi'(r)\ge\psi(r)$, $f(r)\ge\psi(r)$ by comparing derivatives, and $r f'(r)\le2f(r)$ since $f'(r)/r$ decreases. Consequently $\alpha_\infty$ has Lipschitz constant $\le 2/(e\sqrt3)$ in $z$, since $d\arcsin(e^R/2)/dR\le e^R/\sqrt3$. At $l_m=\min(z_m,z_m')$, both $d_\infty$ values are at least $q_m=m+1/3$, so the latter derivative along the interval between their $R$ values is at most $e^{-\pi q_m}/\sqrt3$.

Write the signed count difference as a sum of signed indicators of $(l_m,l_m+\Delta_m)$. On this interval, denote the solution with the later threshold by $+$ and the other by $-$. Since $-d_+'\ge d_+\ge q_m$ there, monotonicity of $d_-$, the threshold formula (3), and (12) give

$$
d_+(z)-d_-(z)
 \ge q_m(l_m+\Delta_m-z)
 -\frac{2\Delta_m}{\pi e\sqrt3}
 -\frac{e^{-\pi q_m}}{\pi\sqrt3}\sqrt{2E}\,e^{-\epsilon l_m/2}.
$$

Integrate against $e^{\epsilon z}$, bounding that weight from below on the positive term and from above on the two subtracted terms. The interchange of the signed sum and the integral is justified by $\sum_m e^{\epsilon l_m}\Delta_m<\infty$ and boundedness of $\delta d_\infty$. Write $S=\sum e^{\epsilon l_m}\Delta_m^2$, $b=\sup_m e^{\epsilon\Delta_m}=1+o(1)$ as $\epsilon\downarrow0$. Cauchy–Schwarz yields

$$
E+\left(\tfrac16-\frac{2b}{\pi e\sqrt3}\right)S
 \le \frac{b\sqrt2}{\pi\sqrt3}
 \left(\frac{e^{-2\pi/3}}{1-e^{-2\pi}}\right)^{1/2}\sqrt{ES}.
$$

For small enough $\epsilon$ the coefficient of $S$ is $>0.03$, the one on the right $<0.10$, forcing $E=S=0$. Hence the thresholds coincide, and so do $d_\infty$ by (11) and $D$ by (10). This proves universality and convergence of the edge data for each $\sigma$.

## Normalization and angular profile

Suppress $X$ as before and write $P_N=N_0-N_1$ for the finite-list count difference (the subscript here labels a count, not the list size). Subtraction in (4) gives

$$
P_N=\ell+(I-\mathcal R)*(\widetilde e_0-\widetilde e_1),\qquad
 \ell=(I-\mathcal R)*\big[\pi^{-1}\arctan(\sinh y/c)\big].
$$

In particular $P_N$ is uniformly bounded, $\ell(y)=1/3+O(e^{-y})$ as $y\to+\infty$, and

$$
\widehat{\ell'}(\xi)=\frac{\cosh(3\lambda\xi)}{\cosh(4\lambda\xi)+1/2}.
 \tag{13}
$$

On every compact subset of $a\in\mathbb C\setminus(-\infty,-1]$, writing $w_a(y)=\sinh y/(a+\cosh y)$,

$$
J_X(a):=\log\frac{g_0(a)}{g_1(a)}
 =\int_0^\infty w_a(y)P_N(y)\,dy
$$

where the logarithms are real for $a>0$. This follows by integrating the logarithmic derivative of $a+\cosh y$ up to each ordinate.

We assert $J_X(a)-\tau/3$ converges locally uniformly to a universal finite function $J(a)$. On $0<y<\tau-A$, replacement of $P_N$ by $\ell$ in the integral costs $o_{A\to\infty}(1)$ uniformly for large $n$. This follows directly by (9) for the discrepancy term without convolution, since $w_a,w_a'$ are bounded uniformly on the compact set. For the convolved term interchange the integrals. The new test is $\mathcal R*(w_a{\bf 1}_{(0,\tau-A)})$, with bounded derivative since $\mathcal R'\in L^1$. On $|y|<\tau-A/2$ use (9) separately on the two halves. Outside that interval use bounded discrepancies and the exponentially small integrated tail of the new test there. Thus the early part of the integral is

$$
\frac{\tau-A}{3}+\int_0^\infty (w_a(y)\ell(y)-1/3)\,dy+o_{A\to\infty}(1)+o_{n\to\infty}(1).
$$

For $y\ge\tau-A$ the translated count difference converges almost everywhere to the universal edge count difference. The integration stops by $\tau+O(1)$ by (7), the count difference is uniformly bounded, and $w_a(\tau+z)\to1$ uniformly for fixed bounded $z$. Dominated convergence for fixed $A$, followed by the uniform smallness of the replacement error as $A$ increases, proves the assertion by the Cauchy criterion. In particular

$$
J'(a)=-\int_0^\infty\frac{\sinh y}{(a+\cosh y)^2}\ell(y)\,dy
       =-\int_0^\infty\frac{\ell'(y)}{a+\cosh y}\,dy .
$$

The boundary term at zero is zero by $\ell(0)=0$.

For $a=\cos\theta,\ 0<\theta<3\lambda$, using (13) and

$$
\int_{\mathbb R} e^{-i\xi y}\frac{\sin\theta}{\cosh y+\cos\theta}\,dy
 =2\pi\frac{\sinh(\theta\xi)}{\sinh(\pi\xi)},
$$

Plancherel gives

$$
\frac{d}{d\theta}J(\cos\theta)
 =\int_0^\infty\frac{\sinh(\theta\xi)}{\sinh(\pi\xi)}
 \frac{\cosh(3\lambda\xi)}{\cosh(4\lambda\xi)+1/2}\,d\xi
 =s\tan(s\theta)-\frac{\sin\theta}{\cos\theta-c}.
$$

Indeed the last ratio under the integral equals
$\sinh(8x)/\sinh(3x)-2\cosh(5x)$, $x=\lambda\xi$, by addition formulas. Integrate with
$\int_0^\infty\sinh(tu)/\sinh(bu)\,du=(\pi/(2b))\tan(\pi t/(2b))$ for $|t|<b$, e.g. by geometric series and the partial fractions of tangent. For the second term the two half-angle tangents add to $2\sin\theta/(\cos\theta+\cos(5\lambda))$. These identities can also be checked by residues.

Therefore $(a-c)\exp(-J(a))$ is a positive constant multiple of $V(a)$ on that interval, hence throughout the slit plane by analyticity. Since $\exp(-\tau/3)=W^{-1/4}$, (2) gives the second claimed asymptotic with some absolute positive prefactor. At the homogeneous list $W=n$, telescoping those increments for $a=C$ gives $m_n\sim L n^{3/4}$, with $L>0$ equal to $4/3$ times the homogeneous increment prefactor. Finally $D_X=C+m(X)/\eta$ for $\sigma=0$ by (29), so universality of $2e^{-\tau}D_X$ proves the same asymptotic with $W$ in place of $n$ for all physical lists. This completes the argument.

## Physical interpretation on the full real list

The rational continuation for $m(X)$ agrees with the nonnegative strip sum for every physical list, as observed in the independent review. Use (26)–(27) and the vacuum tails in sa10, restricting the latter to the nonempty block after their first column. This is a finite nonnegative automaton with three stages (before, between, and after the two sources) and one marked cut between them. The requirement of an initial nonempty column in either pre-source tail when it is nonempty avoids an extraneous multiplicity. Interpolate each row from a physical endpoint $\lambda$ or $2\lambda$ linearly to its target, fixing any row already at an endpoint. All contributing edge weights are continuous and the zero pattern is constant on interpolation parameters $0<t\le1$. On the subgraph reachable from the start and capable of reaching acceptance, convergence is equivalent to strict subunit spectral radius for its recurrent blocks by Perron–Frobenius. It holds near zero by sa10 Lemma 2.3. At a first failure the path sum would diverge, forcing its liminf from the convergent side to be infinite already by finite truncations. This contradicts the continuous bounded rational expression (2) and (29), since $p_n(X)>0$ throughout.
