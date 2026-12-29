# Reflected asymptotics for strip endpoints

Working proof. Use the notation and finite identities of ../tracecheck/strip.md §§1–7, the current estimates and kernel bounds in sa7 §§6.1–6.2, and the smearing and continuation details in reflection.md §§7–10. In particular at physical $x_j=\pm\lambda/2$ a nearest-pair probe across the cut corresponds to displacement $t=1+\sum_j\cos(8u_j/3)$ of the standard honeycomb bridge.

## 1. Statement

Let $\nu=8/3,\ c_s=9/8$, set $t_j=x_j/\lambda$, and put $n=|X|$. Take initially $|t_j|\le1/2$ and a sufficiently small fixed neighborhood of equal proportions of $t_j=1/2,-1/2$ in empirical distributions. The neighborhood is in the topology of weak convergence, relative to this support restriction.

Here are baseline factors. Use $g,M_0,M_1,j_0$ of strip.md §6 with argument $a=\lambda p$. Define

$$
b(x)=\frac{(\cos(2x)+1/\sqrt2)\tan(\nu x/2)}{\sin x},\qquad
 b(0)=\tfrac43(1+1/\sqrt2),
$$


$$
D(t)=\frac{b(2\lambda t)}{3\cos(2\lambda t)}
       \exp\left[2\int_0^\infty g(a)j_0(a)\cosh(at)\frac{da}a\right],
\quad
 \mathcal D(X)=\prod_i D(t_i)\prod_{i<j}
    \frac{b(x_i+x_j)^2 b(x_i-x_j)^2}{4}.
$$

For $t_i=\pm1/2$ this depends only on $n$, and is approximately
$0.92546509109^n\,5.89614664788^{\binom n2}$.


Write $z_X=n^{-1}\sum_j e^{i\nu x_j}$. Then for some real-analytic functions $\mathcal F_Q$ near $\sqrt3/2$, for $Q=0,1$,

$$
n^{-5/48+5Q/4}\frac{p(X)^2}{\mathcal D(X)}(2\mu B(X))^Q
       =\mathcal F_Q(z_X)+o(1).
 \tag{1}
$$

Here the statement at exceptional arguments means continuous evaluation. The proof of (1) does not by itself establish strict positivity at the center. For original homogeneous honeycomb bridges it suffices to show
$\limsup n^{-5/48}p(X)^2/\mathcal D(X)>0$ separately to obtain an analytic profile for individual bridge mass near $t/n=0$.

## 2. Reflected contraction

Follow strip.md §7. Let $S$ exchange labels and write $\sigma_A=+1,\sigma_B=-1$. Put $z=e^{\omega v},\,\omega=2\pi/T,\,l=\omega\lambda,\ a=l\ell$ on mode $\ell>0$. Set

$$
j_\ell=j_0(a)+Qj_D(a)-(-1)^\ell(1-Q)j_E(a).
$$

The right squeeze after (9) is $-S$, so use $(I+M^{-1})/2$ in the Gaussian formula of reflection.md §3. The scalar log per mode besides the determinant ratio is
$-\eta_\ell^\top S M^{-1}\eta_\ell/(2\ell)$. On a field $R=r e_X$ the linear term is

$$
-R^\top(z^\ell S+z^{-\ell}I)M^{-1}\eta_\ell/\ell .
$$

This follows simply by replacing the right $\epsilon I$ in the Gaussian formula by $-S$.


Consequently

$$
Z_{Q,T}=\exp(A_T+B_{Q,T})\,C_{Q,T}\,\mathcal J_{Q,T}
$$

where

$$
\begin{split}
 A_T&=-\sum_{i,j,\ell}\frac{g^2}{\ell}
    [M_0\cosh(a(t_i-t_j))+M_1\cosh(a(t_i+t_j))],\\
 B_{Q,T}&=Ql(n+\tfrac12\sum_j t_j)
   +2\sum_{j,\ell}\frac{g}{\ell}
    [j_\ell\cosh(at_j)+Q k_D\sinh(at_j)],\\
 C_{Q,T}&= \exp[(\log4-T/3-17\lambda^2/(3T))Q^2]\prod_{\ell>0}
   \frac{\exp[(-j_\ell^2/M_++Q^2 k_D^2/M_-)/\ell]}{\sqrt{\det M}} .
\end{split}
\tag{2}
$$

The remaining $\mathcal J_{Q,T}$ uses the outer A+,B+ and central B− streams of strip.md §7, the same factorials, and $\sum_i r_i=-Q$. Put $G,G_T$ as in reflection.md §4. A letter $R=r e_X$ has source

$$
\prod_{j}G_T(v-\sigma_X x_j)^{-r}
 \exp\left[r\sum_{\ell>0}
 \frac{-\frac{j_\ell}{M_+}(z^\ell+z^{-\ell})+
        Q\sigma_X\frac{k_D}{M_-}(z^{-\ell}-z^\ell)}{\ell}\right]
 z^{-Q\sigma_X r}.
 \tag{3}
$$

Indeed $-\log G_T(v)$ has mean $l$, yielding the first $Qln$ in $B_{Q,T}$ by total charge.


The quadratic log on real $y_i=-iv_i$ is

$$
L\log\omega-\sum_{\ell>0}
 \frac{\tfrac12\sum_{i,j\ {\rm doubled}}
       R_i^\top M^{-1} R_j\cos(\ell\omega(y_i-y_j))-L}{\ell}
 \tag{4}
$$

where $L$ counts the original letters. Double by adjoining $S R_i$ at $-v_i$. To check phases, put $\theta_i=\omega y_i$. As in reflection.md §4, the commutation and Gaussian phases result from the sine terms on differences and sums, now

$$
-2i[\sin(\ell(\theta_i-\theta_j))R_i^\top R_j
       +\sin(\ell(\theta_i+\theta_j))R_i^\top S R_j]/\ell
$$

on $i<j$, with no self since $R_i^\top S R_i=0$. Summing gives
$-\exp[i r_i r_j(\theta_i-\sigma_i\sigma_j\theta_j)]$ per pair. Right momentum is $(0,-Q)-\sum_i R_i$, automatically of the required form after imposing total charge. The phase powers combine with the usual momentum powers to give $z_i^{-Q\sigma_i r_i}$ in (3). The contour signs from the plus fields cancel the pair signs $(-1)^{L(L-1)/2}$ since $L=2\#\{+\}+Q$. Thus there is a single common sign $(-1)^Q$ from the left state in $\mathcal J_{Q,T}$. Use $dv/(2\pi i)$ upwards as before.


## 3. Analytic scalar factors

At sufficiently small real $x_j$, $A_T,B_{Q,T}$ are holomorphic in $q_T=e^{-T/3}$ at zero. In fact unfold the positive $\ell$-sums to ordinary or alternating Poisson sums as in reflection.md §5. In $A_T$ the missing zero term vanishes by $M_+=O(a)$ and $g\sim a$. In $B_{Q,T}$ the $Ql$ term shown restores the missing zero terms, since $j_0(0)=j_E(0)=1/4,\ j_D(0)=3/4,\ k_D(a)\sim1/(2a)$. In the $x=e^{-a/2}$ variable each unshifted numerator $g^2M_i,\ g j_0,\ g j_D,\ g j_E,\ g k_D$ becomes polynomial on multiplying by $1-x^{48}$, giving simple transform poles on $i\pi\mathbb Z/12$ except removable zero. Multiplication by the $\cosh,\sinh$ factors leaves the required exponential decay for small shifts on the intermediate horizontal lines. This gives convergent residue series with integer powers of the indicated nome exactly as there.

The constants are

$$
\Lambda(X)\exp(A_\infty+B_{0,\infty})=\mathcal D(X),\qquad
  B_{1,\infty}-B_{0,\infty}=-2\sum_j\log d_0(x_j).
\tag{5}
$$

To see this put $I_i(t)=\int_0^\infty g^2M_i\cosh(at)\,da/a$. Then

$$
g_{0,0,0}(\lambda t)e^{-2I_0(t)}=
 4\cos^2(\lambda t)e^{-2I_1(t)}=b(\lambda t)^2.
$$


Indeed multiplying $g^2M_i$ by $1-x^{48}$ gives coefficients $c_k$ symmetric about $24$ summing to zero. Then $e^{-2I_i(t)}$ equals
$\prod_{k=1}^{47}[2\sin(\pi(k+2t)/48)]^{c_k}$ by the sine product, initially $|t|<1$. Comparison of exponents gives both identities: each $2\sin(\lambda(t+j))$ converts to the product with indices $2j+16m,\ 0\le m<3$, up to signs after taking indices modulo 48; the tangent gives indices $0,12,24,36$ over $6,18,30,42$, and all signs are positive on the real interval. See open.py for these finite comparisons. Pairing $i,j$ and $j,i$ in $A_\infty$ gives the pair factors in $\mathcal D$; for $i=j$, use $e^{-I_0(0)}=2/3$, and the $Q=0$ constant image of $B$ supplies the indicated integral in $D$. For the second identity of (5), $g(j_D+k_D)=2(x^3-x^7)/(1-x^{16})$, $g(j_D-k_D)=2(-x^9+x^{13})/(1-x^{16})$. Thus the extra constant image per slot is $2\log[\sin(\pi(7-2t)/16)/\sin(\pi(3-2t)/16)]$, as claimed.


It is useful to split the remaining factors as

$$
\overline C_{Q,T}=e^{-32QT/27} C_{Q,T},\qquad
  \overline{\mathcal J}_{Q,T}=e^{32QT/27}\mathcal J_{Q,T}.
$$

The transfer $32QT/27$ comes from centering the long-range interaction of total charge $-Q$ at the half-period endpoint as described below. Then

$$
\overline C_{Q,T}
    =\exp[(5/36-5Q/3)T](c_Q+O(1/\Re T)),\qquad c_Q>0.
 \tag{6}
$$

For $Q=0$ the relative error is in fact exponentially small in $\Re T$. As usual bounded imaginary shifts are allowed. The determinant contributes $e^{T/4}$ times a positive constant with exponential relative error, by sa7 §6.2.5 and Poisson summation on the even analytic $\log\det M$. In the remaining sum, divide $-j_\ell^2/M_++Q^2 k_D^2/M_-$ by $a$; the resulting even functions for each parity have poles of order at most two at zero. Subtract the double pole, leaving functions analytic in a strip with $O((1+|a|)^{-2})$ tails. Their sampled sums times $l$ tend by Poisson summation to constants, with exponentially small error apart from the missing regular zero term of order $1/T$ on the even lattice. This zero term vanishes for $Q=0$ because $j_0-j_E=O(a^2)$.


For $Q=0$ the pole contributes $-\sum_{\ell\ {\rm odd}}(4c_s l\ell^2)^{-1}=-T/9$. For $Q=1$, $j_\ell(0)=1$ and $k_D^2/M_-\sim1/(2a)$. Its $1/(2a)$ term cancels the $-T/3$ from (2). After the transfer the symmetric pole contribution is

$$
-\frac{1}{c_s l}\sum_{\ell>0}
       \frac{(1-(-1)^\ell)^2}{\ell^2}=-16T/9.
$$

Together these give (6).

## 4. Contours

First take small real $x_j$. As in reflection.md §§6–7, use sa7 §§6.2.1–3. One change on initial contours concerns total charge at fixed $T$. The doubled lists used with $M$ have a sign flip and interchange A,B at reflection, those used with $M^{-1}$ preserve signs and interchange labels. Thus the relevant pole-channel totals (difference for $M$, sum for $M^{-1}$) are bounded by $2Q$ instead of zero. For initial contours this costs only $O_T(L+1)$: subtract a fixed uniform measure at one row to meet the zero-frequency condition. The regular zero form is changed by that amount. Its other corrections in the pole channel involve the pole-channel dipole, which vanishes by reflection, and a product of the pole-channel total with a second moment of offsets, again $O_T(L+1)$. The complementary channel has zero total by reflection. The same argument applies when finitely many outer points are held fixed, with constants allowed to depend on them.


Consequently the coercive initial-row estimate and operator justification in reflection.md §7 apply unchanged. Fixed-position sources are bounded on these contours, and for fixed $T$ the resulting bound is $\exp(-c_T L^2+O_{T,n}((L+1)\log(L+2)))$. Here and below a displacement singularity at aligned copies of the same stream uses the usual finite part. The left boundary has exponentially damped high modes at small $x_j$, and (9) in strip.md is an exact energy-shell identity with arbitrarily small damping loss. Apply it first on fixed near-central generic outer positions, then move central fields to the central axis and continue as in reflection.md §7. This proves (2)–(4) on the initial reflected streams.

Move original outer A+,B+ fields to offset $-\beta,\ \beta=3/2+\delta$, in $\lambda$ units, for sufficiently small fixed $\delta>0$. Consider the one-letter orders of (3) besides the $G_T$ factor. At the origin chart the coefficient of a growing $z^{\pm\ell}$ in the source of a plus letter, with $x=e^{-a/2}$, is

$$
-\frac{j_0+Qj_D}{M_+}\pm\frac{Q k_D}{M_-}
 =\begin{cases}
    x^3+O(x^4)& (Q=0\text{ or plus sign}),\\
    -2x^2+x^3+O(x^4)&(Q=1\text{ and minus sign}).
  \end{cases}
$$

The sign on the negative-offset side is $+$ for A and $−$ for B; reverse it on the positive side. The half-period chart instead uses $(1-Q)j_E/M_+=O(x^6)$. Thus the only candidate one-body pole during a move occurs at $3/2$, of order one.


It cancels against the self-mirror of (4), whose log order is half the off-diagonal order at 3 and thus one, since

$$
M'=M^{-1}=I(1+x^2)+
       \begin{pmatrix}-1&2\\2&-1\end{pmatrix}x^6+O(x^8).
$$

There are no poles from a central letter at either endpoint. At $|1|$ the one-body orders on outer plus constituents are nonnegative.

The same residue list as in reflection.md §6 results. A plus at $-1$ can bind a central B− if it has label B, or a mirrored central A− if it has label A. Either choice is allowed singly, both may be made together, and repetition is canceled by a double zero. Outer pluses with different original labels can bind across reflection when the first is already at $-\beta$ and the next crosses $-(3-\beta)$. In the doubled description these are same-label across-pairs after mirroring one of the two, and are translated together to $\pm3/2$. Indeed (3) and the quadratic part are invariant under $(v,X)\mapsto(-v,SX)$ as point functions. One can retain actual orientations of all originals and simply use mirrored representatives in computing orders. The elementary orders are exactly those of sa7 §6.2.1, so previously bound pairs cause no further binding, and the alignment orders between central compounds or between translated across-pairs are nonnegative. At a compound against its own mirror the alignment is across labels; the combined order is nonnegative, including during translation. For the latter at the translation limit, the interaction between the two distinct original letters is regular, and the separate simple one-body poles cancel via the individual self-mirrors as above. These checks permit the contour moves with ordinary simple residues. Use the same crude cost $\exp(O(L\log(L+2)))$.


Call a central letter with zero or one binding good. Such a compound of label $X$ contributes one shifted $G_T$ per site, at offset $0$ or at the unbound offset among $\pm1$, respectively. A central letter with both bindings or an across-pair has unit volume factor. An outer letter without binding still has inverse $G_T$ at offset $-\beta$, or equivalently the mirrored $+\beta$ with opposite label. This uses the two elementary product identities of sa7 §6.2.1 about $G_T$ applied with arguments shifted by $-\sigma_X x_j$.

In the **final** contours the factors just listed are holomorphic in $x_j$ on a neighborhood of $[-\lambda/2,\lambda/2]$, since a positive $G$ power can have a pole only starting at absolute offset $5/2$, and the inverse outer argument stays outside $1/2$ and well below the next possible pole. Furthermore for empirical distributions near the equal mixture of the endpoints the same volume bounds hold as in reflection.md §8. Indeed for $s$ real, set
$L_s(t)=\log|G(\lambda t+is)|$. It is even in $t$, strictly negative on $|t|<3/2$, with zeros of the modulus interpreted as $-\infty$ in the log. It satisfies $L_s(3-t)=-L_s(t)$, and is strictly increasing on $(1/2,3/2)$: write it as

$$
-\operatorname{arctanh}
 \frac{2\cos(\pi/6)\cosh(\nu s)\cos(\pi t/3)}
      {\sinh^2(\nu s)+\cos^2(\pi/6)+\cos^2(\pi t/3)}.
$$


At the symmetric mixture good averages are strictly negative and the outer inverse average is $(L_s(1-\delta)-L_s(1+\delta))/2<0$. These strict upper bounds persist after multiplication by $e^{\nu|s|}$, including the two ends of the compactified line by the uniform large-$|s|$ expansions. Upper semicontinuity on that compactification gives a uniform negative bound for nearby averages, including small complex perturbations of the $x_j$. The same holds along the real interpolation shrinking the symmetric pair of atoms to zero. For that observation use $L_s(3-t)=-L_s(t)$, strict monotonicity on $(1/2,3/2)$ and negativity of the inverse on $(3/2,5/2)$.

## 5. Confinement and continuation

Use $T=B+i b'$, $B=(2/\nu)\log n+O(1)$, with bounded $b'$. First take real periods $B$. For each compound use longitudinal coordinate $s_i\in[-B/2,B/2]$, distance $d_i=B/2-|s_i|$, total scalar charge $r_i$ (so $r_i\in\{-1,0,1,2\}$). Both members of a mirror pair have the same distance. Put

$$
q_\ell=\sum_i r_i\cos(\ell\omega s_i),\quad e_\ell=(-1)^\ell,\quad
 q_\ell^*=q_\ell+Qe_\ell,\qquad
 A_\ell=\begin{cases}(1-e_\ell)/4&Q=0,\\1&Q=1.\end{cases}
$$

On unshifted physical axes the low-frequency pole parts in (4), (3) and the transfer $32QT/27$ sum exactly to


$$
\begin{split}
 -\frac1{c_s l}\sum_{\ell>0}
      \frac{(q_\ell^*)^2+2(A_\ell-Qe_\ell)q_\ell^*}{\ell^2}
 &= -\frac{\pi}{2c_s\lambda}\int_0^{B/2}
      \big(H(t)^2+\alpha_Q H(t)\big)\,dt,\\
 H(t)&=\sum_{|s_i|\le t}r_i,\qquad
       \alpha_0=1/2,\quad\alpha_1=2 .
 \end{split}
 \tag{7}
$$

Indeed $q_\ell^*=\ell\omega\int_0^{B/2} H(t)\sin(\ell\omega t)\,dt$. For $Q=1$, the difference from using $q_\ell^2+2q_\ell$ in the numerator on the left is precisely the scalar transfer. In absolute endpoint coordinates $d_i$, the integral on the right is $\sum_{i,j}r_i r_j\min(d_i,d_j)+\alpha_Q\sum_i r_i d_i$.

Here are details on the other parts of the kernels. As in reflection.md §8, subtract $P_s/(c_s a)$ from $M'$ in the pair term and $A_\ell/(c_s a)$ from $j_\ell/M_+$ in the linear term. After dividing by $p=\ell\omega$, these residual transforms are even and regular at zero; their inverse Fourier transforms give decaying local kernels periodized on the line (with half-period shift for alternating coefficients), less their zero modes. The missing zero terms in the full signed sums are $O(1/B)$, and vanish for $Q=0$ by neutrality, since the total doubled charge is $(-Q,-Q)$.


For the remaining odd source in (3) combine with its explicit power of $z$. After removing $Q\sigma_X r$, the derivative of the logarithm with respect to the longitudinal coordinate $s$ is

$$
-i\omega\sum_{\ell\in\mathbb Z}
       (k_D/M_-)(l\ell)\, e^{i\ell\omega s},
$$

using $(k_D/M_-)(0)=1$. This is a periodized decaying kernel of mass $-2\pi i$. The primitive through zero is consequently an odd logarithm, exponentially close to $\mp i\pi$ away from zero on each half of a long period, with its exponential periodic. All these real-axis statements extend as in reflection.md §§8–9: away from the imaginary axis in the longitudinal variable one has the usual analytic exponential series by shifting transforms across the discrete imaginary poles. Near it, restore the corresponding local signed linear terms of (7), split off the local logarithms given by the high-frequency expansions of §4, and use the analytic remainder. This follows by the same subtraction in the second derivative transforms there, or for the odd log in its first derivative. For clarity (7) has only the required local linear kinks because $\min(d_i,d_j)=(d_i+d_j-|d_i-d_j|)/2$; equivalently it is the ordinary Bernoulli quadratic Fourier sum before cancellation of constants and total-charge terms. Thus the comparisons are also valid on shifted streams, with the piecewise-linear real part unchanged under imaginary shifts and with point-split finite parts at local logs.


We claim the bound (9) of reflection.md for the log modulus after the scalar split, that is, for terms of $\overline{\mathcal J}_{Q,T}$:

$$
C(L+1)\log(L+2)-c\sum_j n_j^2
  -c\sum_i d_i-c\sum_{\rm good}e^{\nu d_i},
 \tag{8}
$$

where the $n_j$ count compounds in unit-sized bins. Use the same truncated Poisson smearing and high-mode error comparisons there. The orders of §4 suffice for all logarithmic comparisons. The only changes needed are to retain the square of $q_\ell^*$, not $q_\ell$, in the pole estimate, and to absorb a stronger linear term when $Q=1$.

For the first change, on the smeared doubled rows in sa7 §6.2.2 add a fixed nonnegative even smooth mass-one bump centered at $B/2$ of each label at offset 0 when $Q=1$. This restores zero symmetric total without changing the zero symmetric offset dipole or zero difference total. The cross-label Schur subtraction uses only noncentral signs, unaffected by this addition. The central row need not have its old sign everywhere: the positive Fourier estimate still holds for arbitrary central charge, and the bump comparison for bin counts loses at most $O(1)$ after halving the coercive bound, by triangle inequality. Omitting the bump, the required change in the energy log equals replacing $q_\ell$ by $q_\ell^*$ in its pure quadratic pole part, with error $O(L+1)$. Here the sign convention is that the **augmented** quadratic log uses the starred pole.


To justify this error use the folding kernel $\Xi$ of sa7 §6.2.2. Uniformly on the finite row offsets,
$\Xi(p;t)=P_s/(c_s a)+O(a)$ at zero, and it is bounded at high frequencies. Pairing any row with the smooth bump therefore leaves at most $O(L+1)$ after subtracting the specified pole part. Explicitly the bump Fourier factor differs from 1 by $O(\min(a^2,1))$, and
$\sum_{\ell>0}\min(a^2,1)/(l\ell^2)=O(1)$. The elementary smearing kernel has the same difference bound, uniformly in $L$. The estimate also covers the regular zero form, whose new terms are $O((L+1)/B)$. Indeed the original terms missing there can only involve a total times a second moment of offsets, or a squared total, since the pole-channel dipole vanishes. The total is bounded. The same pole comparison applies to the low-frequency square retained after extracting a factor $1-\epsilon$ and a fixed additional convolution as in sa7, with $\epsilon=1/4$. In particular all these comparisons have error $O(L+1)$ rather than $O(B)$ for bounded order.

It follows that the bound of (7) persists with $H^2$ replaced in the upper bound by $(1-\epsilon)(k*H)^2$ as in reflection.md §8, in addition to the negative bin term and $O((L+1)\log(L+2))$. Use odd extension at both ends; a possible endpoint jump when $Q=1$ contributes only $O(1)$ to the variation bound. Then
$\int |k*H-H|\le C(L+1)$, and $x^2\ge |j|-2|x-j|$ for integer $j$ gives the desired negative multiple of $\int |H|$, except at a cost $C\int H^-$ if the linear term in (7) is too large.


Every particle with negative charge is good, and each nongood particle has charge at least one, so

$$
\int H^-\le\sum_{\rm good}d_i,\qquad
 \sum_{\rm nongood}d_i\le\int |H|+\sum_{\rm good} d_i.
$$

Thus (8) follows upon absorbing any fixed multiple of $\sum_{\rm good}d_i$ into the exponential source cost of §4.

The bending for complex $T$ is as in reflection.md §9 with arbitrarily small slope and fixed translated shape near the endpoints. All terms linear in local separations, including (7), keep their real parts. The remaining decaying pair terms have cost $C\epsilon'\sum n_j^2$ by choosing slope $\epsilon'$, with $O(L+1)$ for one-letter and mean terms. Volume powers in the fixed-size endpoint regions are bounded per letter, and on the rest the other images have bounded cost. This proves (8) on the required complex periods. At least half the compounds are good, since total charge is nonpositive. As in reflection.md §9 this yields summable absolute bounds, even retaining a negative multiple of $\sum d_i$ and a negative term $-c L^2/\log(L+2)$ for large $L$. The real-period identities thus continue to the complex periods for small angles.

## 6. Limits and extraction

In the limit $T=(2/\nu)\log n-3i\alpha,\ |\alpha|\le\pi$, the integrals of $\overline{\mathcal J}_{Q,T}$ have limits depending only on $\alpha$ and a limiting value of $z_X$. Indeed restrict first to bounded order and bounded $d_i$ by (8). Lift all coordinates near the half-period endpoint. In (7) only the endpoint coordinates remain, already independent of period. In the regular pair kernels, endpoint logs, and finite parts only nearest images remain. The odd factor has an endpoint limit by its derivative representation. For the volume factor, the two nearest image tails have leading powers $e^{-\nu(B/2+O(1))}$, whose sums depend on $z_X,\bar z_X$.


Equivalently, on complexified lists the two parameters are $n^{-1}\sum_j e^{\pm i\nu x_j}$. Independent small complex perturbations of the two rapidities of the equal mixture allow their independent variation near $(\sqrt3/2,\sqrt3/2)$, since the two-by-two Jacobian is invertible there. This also proves analyticity in the two parameters, by the locally uniform summable bounds.

For fixed small angles and $n$, the periodized integrals with $A_T+B_{Q,T}$ removed are holomorphic at $q_T=0$ by strip.md §6 and (2)–(5). For large $n$ the Cauchy circle of radius $n^{-1/4}$ lies within the scalar expansions derived by Poisson summation and the original finite contour expansion, since the elementary image factors there have uniform radii for small $x_j$. Therefore

$$
\frac{p(X)^2}{\mathcal D(X)}(2\mu B(X))^Q=
   \frac1{2\pi}\int_{-\pi}^\pi
       \overline C_{Q,T}\overline{\mathcal J}_{Q,T}\,d\alpha .
 \tag{9}
$$

Indeed the left side equals $Z_Q\exp[-A_\infty-B_{Q,\infty}]$. Continue (9) in the $x_j$, along the real interpolation of §4 ending at the required physical lists, using the final contours and normal convergence on neighborhoods of the interpolation. For $Q=1$ the left side can be read throughout as a rationally continued product. In particular no nonvanishing claim on the periodized quantities is needed, and possible singularities in the separate $A_\infty$ and vacancy factors at $|t_i-t_j|=1$ do not interfere. Substitution of (6) and the limiting integrals now yields (1).


For $Q=0$ the error in (1), with the empirical value $z_X$ used directly on the right, is $O(n^{-\gamma})$ for some $\gamma>0$. To see this compare the integral with its endpoint version, cutting at $L\le B,\ d_i\le\epsilon B$ with $\epsilon>0$ sufficiently small. The tails of both integrals are exponentially small in $B$ by (8). Inside this range the nearest local images and (7) are exact in the additive kernels, with missing zero modes vanishing and the remote-image error $O((1+L)^2 e^{-c B})$. The same holds for finite parts since only regular remote terms are being omitted. For the powered $G$ factors the error per letter in the log after retaining both leading terms is $O(n e^{-2\nu(B/2-\epsilon B)})$, also exponentially small. The endpoint bending can be kept fixed throughout the comparison. Integrating using (8) and the exponentially small relative error in (6) proves the stated power estimate. Consequently even an independent $\limsup$ lower bound $p(X)^2/\mathcal D(X)\ge n^{5/48-o(1)}$ suffices to show $\mathcal F_0(\sqrt3/2)>0$ for the homogeneous strip, using balanced signs up to a rounding error.


## 7. Extension to all mixtures of the two triangular rows

In (1) the neighborhood restriction can be replaced by arbitrary lists in $[-1/2,1/2]$ whose $z_X$ stay a fixed positive distance from the two extreme values $e^{\pm i\pi/6}$.

In particular this covers every compact subinterval of $|t|/n<1/2$ for the displacement of §1, up to the harmless single-column shift in $t$. The functions need only be understood on the resulting neighborhoods. Positivity and the asymptotic in ../tracecheck/strip-edge.md now apply to the denominator. The sharpening relies on an extra odd-sector comparison, given in detail because the original coercivity proof of sa7 §6.2.2 uses $\beta$ only sufficiently close to $3/2$.

Take $\beta=2-w$ where $w>0$ is sufficiently small. The residue lists and orders of §4 are unchanged. The high-frequency expansions there now leave a regular strip up to each fixed $\beta<2$, with pair offsets below 4. In translating an across-pair to symmetry its positive and negative absolute offsets remain strictly between 1 and 2, at complementary positions summing to 3. Thus there are no new meetings with central offsets, and an alignment with another across-pair or an unbound outer letter has the same cancellations as before.


At $\beta=2$, the log modulus for each shifted inverse outer $G$ is nonpositive as the absolute offset lies in $[3/2,5/2]$, with equality only at $3/2$, and the analogous fact holds for each good particle. Thus the strict negative averages, also on the compactification used in §4, hold on any fixed compact set of probability distributions on $[-1/2,1/2]$ omitting the two extreme point masses. The property persists at sufficiently small $w>0$. Include the real interpolation shrinking all arguments to zero in this compact set. For analyticity in the two limiting arguments in §6 one may also just use the uniform strict tail inequalities directly on the limiting volumes for nearby parameter values, as the limiting volume logs are linear in the two arguments. This covers point masses away from the endpoints as well.

It remains to justify the coercive bound at $\beta=2-w$. We follow the notation of sa7 §6.2.2, with

$$
P_t=\sinh(at)+\sinh(a(t-1)_+),\quad
 \Xi(t)=M'\cosh(at)-I P_t-H_3\sinh(a(t-3)_+),\quad
 H_3=\begin{pmatrix}-1&2\\2&-1\end{pmatrix}.
$$

In the absolute-row coordinates $t=1,3/2,\beta$, the even Schur cross-label entries after eliminating row zero are

$$
E_{tu}=\frac{2\cosh a-1}{\sinh 4a}P_tP_u-\sinh(a(t+u-3)_+).
$$

Subtract these entries as before. In the **odd** cross-label entries on $1,\beta$, additionally subtract $-c_{tu} E_{tu}$, where

$$
(c_{tu})=\begin{pmatrix}1&7/8\\7/8&2/5\end{pmatrix}.
$$


At $3/2$ no odd coordinate occurs. Thus between the signed rows of two labels the whole subtraction is a nonnegative multiple of $E_{tu}$, namely $1-c_{tu}$ for the same offset sign and $1+c_{tu}$ for opposite signs, with $c=0$ if a $3/2$ occurs. Its integrated contribution including the regular zero mode is nonnegative because the measures on all these noncentral rows have one sign and $E_{tu}/p$ still has nonnegative inverse Fourier transform.

To check the latter use the folded transform in sa7, $Y=\cosh(2s)$. It suffices that

$$
\prod_{i\in\{t,t-1\},\ j\in\{u,u-1\}}
   \frac{J(\cos(\pi(i-j)/4))}{J(\cos(\pi(i+j)/4))}\ge1,
 \qquad
 J(z)=\frac{Y^2+\sqrt2\,Yz+z^2-1/2}{Y+z}.
$$

The same transform applies up to $t+u=4$, approached from below, since the reflected term in that calculation is still the single one at 3. Clear the denominators and cancel identical factors. The resulting difference of products has degree at most $3r-1$ in $Y-1$ when retaining $r$ nontrivial pairs $(i,j)$, by cancellation of the leading monomials. All coefficients through this degree are strictly positive at $w=0$ except the constant when $t=u=2-w$. That constant and its first derivative vanish there, but its second derivative is $\pi^2(3+2\sqrt2)/8$, giving the claim for $w$ sufficiently small.


After the subtractions the even Schur same-label matrix is unchanged, with entries

$$
P_u\cosh(at)+P_t\cosh(au)
 -\tfrac12(P_{|t-u|}+P_{t+u})-M_0 P_tP_u+
     \tfrac12\sinh(a(t+u-3)_+).
$$

The two odd channels are

$$
\frac{\Xi_\pm(|t-u|)-\Xi_\pm(t+u)}2 \ \pm c_{tu} E_{tu}.
$$

At $w=0$ each matrix is strictly positive with bound $c\min(a,1)$. Here is an exact algebra check. With $x=e^{-a/2}$, divide each leading minor of size $j$ by $(1-x)^j$. The reduced rational functions have numerator/denominator degrees $(7,8),(6,8),(5,8)$ in the even matrix and $(23,24),(34,36)$ in each odd one. Numerator and denominator have no zeros on $[0,1]$ and the quotient there is positive. These checks by Sturm's test and the six product comparisons above are in openenergy-cert.py. The entries themselves vanish at least linearly at $a=0$ by cancellation of the pole, so this gives the bound including the regular limit after division by $a$. On any compact $a$-range the estimate persists at small $w$ by continuity.

For large $a$ set $v=e^{-aw}\in[0,1]$. The same-label even matrix is
$\operatorname{diag}(1/4,1/4,1/2-v^2/4)+O(e^{-c a})$, and the odd matrices are

$$
\begin{pmatrix}
 1/2 & (1\mp1/8)v/2\\
 (1\mp1/8)v/2 &1/2+(1/4\mp3/10)v^2
 \end{pmatrix}+O(e^{-c a}).
$$


These follow from the folded high-frequency expansion, using the same $H_3$ coefficient at offsets 3 and 4 and retaining $t=4$ only in the limiting formula. For example $\Xi(\beta-1)=v I/2+O(e^{-c a})$, $\Xi(\beta+1)=v H_3/2+O(e^{-c a})$ and $\Xi(2\beta)=v^2 H_3/2+O(e^{-c a})$. Both odd determinants are bounded away from zero uniformly in $v$; the remainders are uniform at sufficiently small $w$. This finishes the coercivity check. The square-completion column operations, regular zero form and extraction of the low-frequency pole fraction now work exactly as in sa7, and all smearing estimates of §§5–6 apply for a chosen fixed $w>0$.


## 8. A first overlap beyond displacement $n/2$

Here is a further contour adjustment. It covers the two extreme point masses of §7 and a fixed (possibly very small) additional proportion of flat rows. Choose centered $\beta=2-w$ as in §7. Translate **all** final offsets of A by $-d$, those of B by $d$, where $d=\sqrt w$. This is compatible with reflection. Initially do this at small rapidities $x_j$.

The same-label residues are unchanged. During the translation the opposite-label offsets of opposite signs of charge stay at distance $<3$. Same-charge cross-label offsets can reach 3 or 4, with order $+2$ there, and stay below 6. The one-site checks of §4 extend up to absolute offset $2+d$. Indeed through the next order the origin coefficients displayed there are $-x^4$ in the first case and $-3x^4$ in the second, so no pole at offset 2; the quadratic self gives an additional zero. This uses the high-frequency expansion

$$
M'=I(1+x^2)+H_3(x^6+x^8)+O(x^{12}).
$$

Thus no extra binding or one-letter residue is needed.

For the energy proof replace every integrated subtraction of §7 by the **same subtraction times $e^{-2ad}$**. On the spatial line this corresponds to convolution with a positive Poisson density, preserving the required nonnegativity on every signed row combination including the zero mode. Keep the same even/odd coordinates indexed by the original unshifted offsets. For bounded frequencies including zero the resulting matrices have the same strict estimate at all small $w$, by continuity of the regular zero form. More explicitly the change in each folded $\Xi$-entry is $O(a d)$ on bounded intervals, since $\cosh(a t)$ changes by $O(a^2 d)$, and $E_{tu}=O(a)$ there too.


At large frequencies every same-label entry is unchanged. For cross-label terms not approaching offsets $3,4$ both matrices have exponentially small entries. The surviving elementary terms at these offsets have the form $e^{-a|j|}$ before translation and $e^{-a|j\pm2d|}$ after, with $|j|\le 2w$. The latter equals $e^{-2ad}e^{-a|j|}+O(w/d)$ uniformly by the mean value theorem. The same relation for the **adjusted** entries follows from the chosen Poisson damping. Thus at large frequencies the shifted adjusted matrix is a convex combination of the unshifted adjusted matrix and its block diagonal in the two labels, up to $O(w/d+e^{-c a})$. Both matrices in this combination have the same strict lower bound. This proves uniform coercivity by taking the large-frequency threshold first and then $w$ small. The pole channel and retention argument are as before. In particular there is no need to estimate the full pole by perturbing a regular term.

All remaining bounds of §§5–6 therefore work on these rays, subject to the volume estimates. For $x_j=-\lambda/2$ the relative shift is now $1/2-d$ in absolute units, so all good arguments have absolute offsets $<3/2$ while the inverse outer offsets lie strictly between $3/2$ and $5/2$. For $x_j=-3\lambda/2$ the extreme good offset is $5/2-d$, strictly below the first pole, and the smallest inverse outer offset is $1/2+d-w$, strictly above the last pole in that band. This proves holomorphy along the real interpolation to these lists. Uniform strict bounds continue to hold for lists of the former type with at most a sufficiently small fixed proportion of the latter type by compactness, including the interpolation from zero. Thus (1) holds in that additional region.


The denominator on adding flat rows is explicit by sa10 (19); ${\cal D}$ gains exactly the square of the same factor. This follows also from (13)–(14) of ../tracecheck/strip-edge.md at $v=3\lambda$, since $D(3/2)=1$, and the elementary tangent identity for the flat row extends to a second flat row by continuity. The width $W$ in that note is unchanged. The limiting functions in the extra region agree with those in §7 on their overlapping physical lists by uniqueness in (1). For example continue through mixtures of the endpoint $-1/2$ and a small fraction of $-1/2+\epsilon$, where either proof applies. On an open set of moments from interior perturbations the limiting analytic functions are the same, hence the analytic continuation is unambiguous. Reflection or the same argument with signs interchanged covers the other end.

Consequently, using the strip-edge denominator,

$$
h^{5/4} B_h(t)=b_{\rm st}(t/h)+o(1)
$$

locally uniformly in $|t|/h<1/2+\epsilon_0$ for some $\epsilon_0>0$, with an even real analytic function $b_{\rm st}$ at least separately on the interior pieces. To see the asserted scaling in a common coordinate, take total rapidity length $n$, height count $h$ and endpoint displacement $t$. Then $z_X=(\sqrt3 h/2+i(1-t))/n$. Formula (1) with $p^2/{\cal D}\sim C_{\rm st}h^{5/48}$ gives $(h/n)^{55/48}{\cal F}_1(z_X)/(2\mu C_{\rm st})$ for the normalized bridge. One may use the same fixed small positive ratio $(n-h)/h$ of flat rows just to either side of the joining aspect, balancing it with a small proportion of the opposite physical sign.
