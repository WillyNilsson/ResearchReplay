# Reflected contours for the homogeneous folded gas

Working analysis, pending audit. Assume folded.md and its inputs, and the analytic estimates of sa7 §§6–7 with the strengthenings below. The objective here is existence of a homogeneous profile, including the first moment with insertion, rather than only upper bounds on a logarithmic scale.

## 1. Homogeneous reduction and target

Use notation of folded.md, $N=m+n,\ d=\sqrt2,\ b=3\lambda,\ c_\star=4\cos\lambda$. Write $c_s=9/8,\ \nu=\pi/(3\lambda)=8/3$, and $\mathbf m=(m,n)^t$. We compare two splits of the **same** $N$ into groups, requiring $4\mid m-n$ and both groups at least $\eta N$ for any fixed $\eta>0$. For any converging sequence of fractions $m/N$, and similarly $\widetilde m/N$, we seek existence of

$$
\lim N^{-3/4}(S(0^m\mid0^n)-S(0^{\widetilde m}\mid0^{\widetilde n})).     \tag{1}
$$

The comparison avoids using a reflected gas with only one nonempty group. In particular every charge family will have a macroscopic source.

For the gas in folded.md extract the all-vacant product

$$
L_{mn}=(2+d)^{2m^2+2n^2-N}16^{mn}.
$$

The remaining scalar mass $Z_{mn}$ is $p_{2N}(1^{2N})/L_{mn}$. The marked version $Y_{mn}$ inserts the difference of the W-sum from its value for the empty configuration. Thus

$$
S_{mn}-S_{\widetilde m\widetilde n}
      =\frac{\cos\lambda}{d}
        \left(\frac{Y_{\widetilde m\widetilde n}}{Z_{\widetilde m\widetilde n}}-
              \frac{Y_{mn}}{Z_{mn}}\right).
$$


Here are single-contour representations. Use $K_t$ of sa7 §5.4, indexed by same/different label $t=0,1$, and set

$$
U(v)=\frac{\sin(v-\lambda/2)\sin(v+3\lambda/2)}
            {\sin(v+\lambda/2)\sin(v-3\lambda/2)},\qquad
 V(v)=\frac{\cos^2(v-\lambda/2)}{\cos^2(v+\lambda/2)}.
$$

Write $U_0=U,U_1=V$ and for $s=v+\lambda/2$ take

$$
R(v)=\frac{f_+(s)}{\mu f_0(s) U(2s-\lambda/2)},\qquad
 W_*(v)=\frac{2\sin 2v}{\cos\lambda}.
$$

Sum over two letter counts, labels A,B, with factorial denominators. Each letter of A carries

$$
c_\star R(v) U(v)^{2m}V(v)^{2n}\,\frac{dv}{2\pi i}
$$

on a small positive circle about $-\lambda/2$. For B interchange $m,n$. Each pair has interaction $K_t(v_i-v_j)/K_t(v_i+v_j)$. The resulting sum is $Z_{mn}$; inserting $\sum_i W_*(v_i)$ gives $Y_{mn}$.

Indeed start with small generic angles $r_j$, replacing each squared source $U_t(v)^2$ by $U_t(v-r_j)U_t(v+r_j)$, and divide by the corresponding nonhomogeneous vacant factor. A letter at $v=h_j r_j-\lambda/2$ represents either active label $h_j=\pm1$. These are the only enclosed poles and are simple; the factor $R$ is regular near $-\lambda/2$. The single-cell residue divided by the redundant reflected self-factor is $f_{h_j}(r_j)/f_0(r_j)$, since $c_\star\operatorname{Res}_{v=-\lambda/2} U(v)=\mu$.

Apply the pair ratios in sa7 §5.4 first to the two unreflected letters, then to the second reflected letter with reversed sign, producing the claimed quotient. Reusing the same site gives a zero from $K_0(0)$ or $1/K_0(-\lambda)$. This also gives finiteness on taking the homogeneous limit. Direct subtraction of the vacuum W gives $W_*$.

## 2. Periodization

Use a real period $T$ in $y=-iv$, $\omega=2\pi/T,\ a=\lambda p$, and the matrix $M(p)$ of sa7 §6.1, with $P_s,P_d$ projecting on $(1,\pm1)$. We will continue to $\Re T=(2/\nu)\log N$, bounded imaginary parts. For reference,

$$
M_\pm(p)=\frac{\cosh4a-\cosh3a+\cosh2a\pm(1-2\cosh a)}{\sinh4a}.
$$

Write $\mathcal K(y)=\log K(iy)$ using $K_0,K_1$ for the diagonal, off-diagonal entries respectively. Use exactly the periodization $\mathcal K_T$ of sa7, so one periodizes $\mathcal K(y)-4P_d |y|$ and adds $4P_d |y|$ back. The constant $c_{\star,T}$ uses half the finite part of the diagonal at zero after subtracting $2\log|y|$.

On the physical axis put

$$
F_R(iy)=i\,\operatorname{sgn}y\, R(iy)\exp[\mathcal K_{AA}(2y)/2],\qquad
 F_E(v)=F_R(v)\left[\frac{\sin(2\lambda+v)}{\sin(2\lambda-v)}\right]^{-3}.
$$

These have odd imaginary logarithms vanishing at zero. Indeed $F_R(0)=1$ continuously, and


$$
F_R(v)^2=-R(v)^2 K_0(2v)=
  \frac{\sin(3\lambda-v)}{\sin(3\lambda+v)}
  \prod_{t\in\{1/2,1,7/2\}}\frac{\sin(t\lambda+v)}{\sin(t\lambda-v)} .
$$

The two logarithms of $F_R,F_E$ tend at $i\infty$ to $3\pi i/4,-3\pi i/4$. Introduce the endpoint test

$$
W_e(v)=-2\tan v\,\sec^2 v/(8\cos\lambda).
$$

The test parameter $\theta$ is bounded complex. For each of $\log U,\log V,\log F_R$, let $L_T(v)$ mean the symmetric sum of its translates $L(v+ijT)$ over integers $j$, with branches vanishing at zero. For $\log F_E,\ W_e$ use instead half-period translates $j+1/2$, paired about zero. The first two log functions tend at $i\infty$ to $\mp 2i\lambda$. Write

$$
L_{A,T}=2m(\log U)_T+2n(\log V)_T+
     (\log F_R)_T+(\log F_E)_T+\theta (W_e)_T,
$$

again interchanging $m,n$ for B. The total log gains $-4\pi i\kappa$ per period for A and the opposite for B, where $\kappa=(m-n)/4$.

For the old finite-period sum $Z_{mn,T}(\theta)$ the letter at $v=iy$ has density

$$
c_{\star,T}(-i\,\operatorname{sgn}y)
    \exp[L_{X,T}(v)-\mathcal K_{AA,T}(2y)/2]\,dv/(2\pi i),           \tag{2}
$$

and pair logs are $\mathcal K_{XY,T}(y_i-y_j)-\mathcal K_{XY,T}(y_i+y_j)$.

 Include the common factor

$$
\Theta_T(D)=\frac{\sum_{j\in\mathbb Z} e^{-T j^2+4jD}}
                    {\sum_{j\in\mathbb Z} e^{-T j^2}},
  \qquad D=\sum_i e_{X_i} y_i,\qquad e_A=1,\quad e_B=-1.
$$

Use meromorphic continuation to the small circles, and the same letter sum and factorials as in §1. Below we check the relevant one-body continuations explicitly. Near bounded $v$ the density (2) is the trigonometric one times a factor regular and nonzero: extract $R(v)$, leaving all the noncentral image factors. All these corrections are holomorphic in $e^{-T}$ near zero, since the elementary ratio logarithms after subtracting their limits have convergent $e^{-2|y|}$-series on the tails. The extra theta sum introduces no pole there. The residue argument using split rapidities works as before (use real translates of each periodized $U,V$ for the corresponding sources), so each term with more than N letters vanishes. Moreover

$$
(W_e)_T(v)=e^{-T} W_*(v)+O(e^{-2T})
$$

locally uniformly on the small circles, by expanding the nearest two images. Thus at fixed $m,n$,

$$
Z_{mn,T}(0)=Z_{mn}+O(e^{-T}),\qquad
 \partial_\theta Z_{mn,T}(0)=e^{-T}Y_{mn}+O(e^{-2T}).               \tag{3}
$$


Here are the source Fourier conventions, using $z=e^{\omega v}$ and $\mathbf 1=(1,1)^t$. On the physical axis the paired source $L_T$ has linear winding term $-2i\omega\kappa y(1,-1)^t$, and remaining sum

$$
\sum_{\ell>0} \eta_\ell(z^\ell-z^{-\ell})/\ell,\quad
 \eta_\ell=-2M(p)g(a)\mathbf m+
   (j_R(a)+(-1)^\ell(j_E(a)+\theta j_W(a)))\mathbf 1,
$$

where $p=\ell\omega,\ a=\lambda p$, and

$$
\begin{split}
 g(a)&=\sinh(a)/\cosh(3a/2),\\
 j_R(a)&=\frac{\sinh(7a/2)+\sinh(3a)+\sinh(a/2)-\sinh a}{2\sinh4a},\\
 j_E(a)&=j_R(a)-3\sinh(2a)/\sinh(4a),\\
 j_W(a)&=-p^3/(16\cos\lambda\,\sinh4a).
\end{split}
$$

Indeed $\log[\sin(t\lambda+v)/\sin(t\lambda-v)]$, $0<t<8$, gives coefficient $\sinh((4-t)a)/\sinh(4a)$, by Fourier transforming its derivative as in sa7 §6.1. In particular the matrix for $-\log U,-\log V$ with the second row interchanged has entries $(\sinh(7a/2)-\sinh(5a/2))/\sinh4a,\ -2\sinh(a/2)/\sinh4a$. It equals $M g$ by direct multiplication. For $j_W$ use $W_e(iy)=i(\operatorname{sech}^2 y)'/(8\cos\lambda)$ and the elementary transform $\pi p/\sinh(\pi p/2)$ for $\operatorname{sech}^2 y$.

## 3. Oscillator boundary states and folding

Use the two-label level-one currents $E_R(v)$, oscillator commutators and energy $H$ of sa7 §6.1.1 on integer momenta $\mathbf p\in\mathbb Z^2$. Here $R=\rho e_X$ with $\rho=\pm1$, now $e_X$ denotes a unit coordinate vector in field subscripts. Explicitly

$$
E_R(v)=\omega V_R z^{-2R\cdot\mathbf p-1}
  \exp(-\sum c_\ell z^{-\ell} R\cdot a_\ell^*)

  \exp(\sum c_\ell z^\ell R\cdot a_\ell),
 \qquad c_\ell=\sqrt{2/\ell},
$$

with $V_R$ translation by $R$. The right boundary is the tensor product of two copies of

$$
|B_\tau\rangle=\exp(\tfrac12\sum_{\ell>0} a_\ell^{*2})
              \sum_{p\in\mathbb Z}\tau^p |p\rangle,\qquad \tau=-1.
$$

Use the left boundary

$$
\langle U|=\sum_{h\in\mathbb Z} e^{-4\omega\lambda(h-\kappa)^2}
 \langle h,-h|\exp\!\left[\sum_{\ell>0}
   \left(\tfrac12 a_\ell^t r_\ell a_\ell+\ell_\star^t a_\ell\right)\right],
\quad r_\ell=(M-I)(M+I)^{-1},\quad
 \ell_\star=c_\ell(I+M)^{-1}\eta_\ell .
$$

These are formal energy-shell expressions; energy bounds are given below.

**Old contraction.** A list of plus fields with smaller radii on the left has normalized matrix coefficient between these boundaries equal to the old integrand (excluding the contour differentials). Normalize by $\langle U|B_{-1}\otimes B_{-1}\rangle$, including the convergent momentum and vacuum oscillator factors. To check this and the reflected calculation, the elementary Gaussian identity at a level, scalar or vector, is

$$
\langle e^{a^t r a/2+\ell_\star^t a}\ e^{h^t a^*}e^{k^t a}
           e^{\epsilon a^{*t}a^*/2+\beta^t a^*}\rangle
  =\frac{\exp[\epsilon k^t k/2+\beta^t k+
  (\epsilon\ell_\star^t D\ell_\star+2\ell_\star^t D u+u^t r D u)/2]}
       {\sqrt{\det(I-\epsilon r)}},
$$

where $D=(I-\epsilon r)^{-1},\ u=h+\epsilon k+\beta$, obtained by translating $a^*$ and summing the remaining Gaussian derivatives. In the old case $\epsilon=1,\ \beta=0$. The source term from each field is precisely its nonwinding Fourier sum in §2. To see the real quadratic terms, set $t_i=\omega y_i$ on the real axis. At each mode $\ell$, for each $i<j$ the exponent contribution from normal ordering and the Gaussian is $R_i^t$ times

$$
[(M-I)e^{-i\ell(t_i+t_j)}+(M+I)e^{i\ell(t_i+t_j)}
 -(M+I)e^{i\ell(t_i-t_j)}-(M-I)e^{-i\ell(t_i-t_j)}]/\ell
$$

times $R_j$. The self contribution is
$[M_{XX}(\cos(2\ell t_i)-1)+1+i\sin(2\ell t_i)]/\ell$
in addition to $\log\omega$. The commutation factor phases sum to $-2t_j$ modulo $2\pi$ per equal-label pair using $\sum_{\ell>0}\sin(\ell t)/\ell=(\pi\operatorname{sgn}t-t)/2$ on $(-2\pi,2\pi)$; the self phase is $\pi\operatorname{sgn}t_i/2-t_i$. Momentum powers cancel the linear phases except for $-2\omega hD$ with $D$ as in §2: the momentum on the right is $(h,-h)-\sum_i R_i$. The right sign then leaves $-i\operatorname{sgn}y_i$ per letter.

Finally Poisson summation of the momentum sum gives

$$
e^{-2i\omega\kappa D-4D^2/T}\Theta_T(D).
$$

The first term supplies the source winding. By the transform in sa7 §6.1, Fourier modes at $\pm\ell$ for the periodic kernel

$\mathcal K_T(y)-4P_d(y^2/T+T/6)$ are $-M(\ell\omega)/\ell$. Its mean cancels from the differences; restoring the subtracted quadratic in difference minus mirror (each self with half weight) gives exactly $-4D^2/T$. Subtracting $2\log|y|$ in a diagonal self finite part produces the $\log\omega$ above. This proves the claimed contraction by continuation from generic distinct positions.

**Boundary rotation.** Work now with a single label. Let $e,f$ be raising and lowering zero modes, integrals of $E_\pm(v)\,dv/(2\pi i)$ on nearby upward axes for one period. Write $X_\pm(z)=E_\pm(v)/\omega$. Then

$$
\boxed{\quad e^e |B_\tau\rangle=e^{f/2}
 \exp\left[-\tfrac12\sum_{\ell>0}a_\ell^{*2}
       -\tau\sum_{\ell>0\ {\rm odd}}c_\ell a_\ell^*\right]|0\rangle.\quad}       \tag{4}
$$

Indeed the shellwise current commutators from sa7 §6.1.2 give the $\mathfrak{sl}_2$ adjoint action with

$$
H(z)=2p-\sum_{\ell>0}\sqrt{2\ell}(z^{-\ell}a_\ell^*+z^\ell a_\ell).
$$

On the right state the formal distribution identity

$$
(X_+(z)+X_-(z^{-1}))|B_\tau\rangle
       =\tau z^{-1}\sum_{k\in\mathbb Z}z^{2k}|B_\tau\rangle
$$

is immediate by translating the creation exponential. In fact at final momentum $p$ the common shifted oscillator part carries linear term $\sum c_\ell(z^\ell-z^{-\ell})a_\ell^*$. After pulling out $\tau^{p-1}z^{-2p+1}$ the two geometric series are $\sum_{k\ge0}z^{2k}$ and $\sum_{k<0}z^{2k}$.

At each fixed output energy the common shifted exponential truncates and reduces to one on the bilateral delta. Add the identity at $z^{-1}$, and apply $e^{-f/2}e^e$, which conjugates $X_++X_-$ to $H$. Thus the transformed state has $H(z)+H(z^{-1})=2\tau z^{-1}\sum_{k\in\mathbb Z}z^{2k}$ acting scalarly. Coefficient comparison gives momentum zero and

$$
(a_\ell+a_\ell^*)|\mathrm{state}\rangle=
       -\tau c_\ell\,1_{\ell\ {\rm odd}}|\mathrm{state}\rangle .
$$

This determines the vector with its unchanged energy-zero coefficient, proving (4). The reasoning is coefficientwise: zero modes preserve the finite-dimensional energy shells, and their adjoint identities with individual affine modes hold between shells.

## 4. Reflected representation

Deform each small circle to the central axis at real part $-\epsilon_1\lambda$ minus an outer axis at $-b_0\lambda$, where $b_0>1/2$ is sufficiently close to $1/2$. The individual integrands have period $iT$ on their cylinders (equivalently, use the integer momentum representation). For the one-body aspect, write the density near $v=0$ as in §2 by splitting off $R(v)$, keeping its central source powers. In the half-period endpoint chart $v=iT/2+w$, the local $F_E(w)$ differs from $F_R(w)$ only by a regular nonzero factor through $|\Re w|<2\lambda$. Thus the same cancellation of a possible spurious singularity at $w=-\lambda/2$ holds there. The self finite part on that chart uses $2w$ modulo the period. Powers $U^{2m}V^{2n}$ have poles in the swept band only at the intended central source. Pair poles cannot intervene: differences are less than $\lambda$, and sums with negative real part have no zero of the mirror denominator until absolute real part $2\lambda$.


After deformation all outer fields are plus with coefficient $-1$; the ordered exponentials of central plus fields act directly on the right boundary. Apply (4) in both labels. The new central fields are minus with coefficient $1/2$, and may be placed on $\Re v=0$. The reflected right boundary has $\epsilon=-1$ and $\beta=c_\ell b_\ell$ where $b_\ell=1_{\ell\ {\rm odd}}\mathbf1$; its momentum is zero. Consequently closing on the left requires

$$
\sum_i R_i=(h,-h),\qquad \sum_i \rho_i=0,\qquad
  h=\tfrac12\sum_i e_{X_i}\rho_i.
$$

We give the resulting formulas, with convergence details in later sections. Put

$$
j_\ell=\tfrac12-j_R(a)+(-1)^\ell(-\tfrac12-j_E(a)-\theta j_W(a)),\qquad M'=M^{-1}.
$$

Thus $b_\ell-\eta_\ell=2Mg\,\mathbf m+j_\ell\mathbf1$. The common multiplier outside the field sum is

$$
\begin{split}
 \mathcal P_T&=
 \frac{\prod_{\ell>0}\det M(\ell\omega)^{-1/2}}
      {\sum_{h\in\mathbb Z} e^{-4\omega\lambda h^2}}\,
 \exp\left[\sum_{\ell>0}\frac{1_{\ell\ {\rm odd}}-j_\ell^2/M_+}{\ell}\right],\\
 A_T&=-4\omega\lambda\kappa^2-
          2\sum_{\ell>0} \frac{g(a)^2 \mathbf m^t M\mathbf m}{\ell},\qquad
 B_T=-2\sum_{\ell>0}g(a) j_\ell/\ell,\\
 Z_{mn,T}(\theta)&=\mathcal P_T\exp(A_T+N B_T)\,\mathcal J_T .       \tag{5}
\end{split}
$$


Indeed the log of the ratio of oscillator contractions with no fields at level $\ell$, apart from the determinant, is

$$
\frac{b_\ell^t b_\ell-(b_\ell-\eta_\ell)^t M'(b_\ell-\eta_\ell)}{2\ell}.
$$

The remaining terms describing $\mathcal J_T$ are as follows.

* One-body source for label X of size $m_X$ and charge $\rho$:

$$
G_T(v)^{-2m_X\rho}\exp(\rho\,\mathcal B_T(v)),\quad
 G(v)=\frac{\cos(\nu v)-\cos(\pi/6)}{\cos(\nu v)+\cos(\pi/6)},\quad
 G_T(v)=\prod_{k\in\mathbb Z}G(v+ikT),\quad
 \mathcal B_T(v)=\sum_{\ell>0}
      \frac{j_\ell}{\ell M_+}(z^\ell+z^{-\ell}).
$$

Here and in quadratic kernels, series on the physical axis are continued meromorphically after exponentiating and combining the indicated factors. In fact the reflected Gaussian linear exponent for one plus field is

$$
\sum_{\ell>0}\frac{(2m_X g+j_\ell/M_+)(z^\ell+z^{-\ell})+
                     1_{\ell\ {\rm odd}}(z^\ell-z^{-\ell})}{\ell}.
$$

The first volume term gives $-2m_X(\log G_T+\omega\lambda)$ by the transform of sa7 §6.1.2. The omitted mean cancels the $+8\omega\lambda\kappa h$ in the left weight over the list. The odd term gives the phase $i\operatorname{sgn}y$ on the real circle (raised to $\rho$ for either sign).

* The quadratic terms are **half** the reflected charge energy for the doubled list consisting of each letter and its mirror at $-v$ with the **same** charge. Explicitly on generic real positions $v_i=iy_i$, the log is


$$
L\log\omega -4\omega\lambda h^2
  -\sum_{\ell>0}
   \frac{\tfrac12\sum_{i,j\ {\rm doubled}}
                  R_i^t M' R_j\cos(\ell\omega(y_i-y_j))-L}{\ell},   \tag{6}
$$

where $L$ counts the original letters. Equivalently use the pair kernel $k_T$ of sa7 §6.2.4 (with $L_*=\pi P_s/(c_s\lambda)$), taking half the ordinary doubled log interaction including finite parts. Indeed the regular zero mode from $M'_- \sim 2\lambda p$ gives exactly $-4\omega\lambda h^2$, and the quadratic and constant corrections in the symmetric channel vanish by total neutrality and zero dipole of the doubled list.
* Phases in the quadratic terms can be checked as in §3. The difference terms still have the same ordering phase, the phase from the mirror flips sign. Thus on a pair the phase is $2t_i R_i\cdot R_j$ modulo $2\pi$, and the self phase is $-\pi\operatorname{sgn}y_i/2+t_i$. Right momentum zero cancels the linear phases. Combining the remaining self sign with the odd linear term gives exactly $\rho_i$. Thus the total numerical coefficients per original letter, including the contour signs, are $-1$ on outer plus and $-1/2$ on central minus. Integrals use $dv/(2\pi i)$ upwards with the appropriate factorials.

## 5. Scalar normalization

The form of (5) permits coefficient extraction in the small nome $q_T=e^{-T/3}$. Both $A_T$ and $B_T$ are holomorphic in this nome at zero with

$$
A_\infty=2N^2\log(2/3)+mn\log\big((2+d)^4/16\big),\qquad B_\infty=0,
 \qquad \partial_\theta B_T=O(q_T^3).                             \tag{7}
$$


Here are details. Put $l=\lambda\omega$. Extend the summands evenly to the full lattice $a\in l\mathbb Z$, using an ordinary and an alternating lattice sum for $B_T$. In $A_T$ the missing zero term cancels the displayed $-4\omega\lambda\kappa^2$, using $M_-\sim1/(2a)$, $g\sim a$. The two zero terms of $B_T$ cancel each other. The functions before sampling are linear combinations of

$$
\frac{g^2 M_{AA}}a,\qquad \frac{g^2 M_{AB}}a,\qquad
  \frac{g(1/2-j_R)}a,\qquad \frac{g(-1/2-j_E-\theta j_W)}a.
$$

Their poles are simple on $i\pi\mathbb Z/12$ away from zero, by the explicit formulas (the $M_\pm$ numerators have factors $2\cosh a-1$); along lines midway between poles they decay exponentially in real part with polynomial growth in height. Poisson summation therefore gives convergent residue power series in $q_T$, using frequencies $2\pi k/l$ or $2\pi(k+1/2)/l$. For the $\theta$ term the closest possible pole is $i\pi/4$, giving the last estimate in (7).

Only the first three functions have a constant Poisson image. To evaluate these multiply their numerators by $1-x^{48}$, $x=e^{-a/2}$, obtaining symmetric polynomials $\sum_{j=1}^{47}c_j x^j$ with $c_j=c_{48-j}$ and $\sum c_j=0$. As in sa7 §6.1.4 the negative integral over the full line equals $\sum c_j\log\sin(\pi j/48)$. For clarity the three sums are, respectively,

$$
2\log(2/3),\qquad 2\log((2+d)/3),\qquad 0.
$$


These finite sine products can be checked by squaring to remove half-powers and reducing at a primitive 96th root. They give exactly (7).

The remaining common multiplier satisfies, for bounded imaginary parts of $T$,

$$
\mathcal P_T=e^{5T/36} (\mathcal P_\infty(\theta)+o(1)),             \tag{8}
$$

uniformly on compact $\theta$-sets, with $\mathcal P_\infty$ analytic and nonzero. Indeed $\log\det M$ is regular at zero and decays exponentially. Euler summation and the integral of sa7 §6.2.5 show that $-\tfrac12\sum_{\ell>0}\log\det M(\ell\omega)=T/4+\mathrm{const}+o(1)$. For odd modes the quotient $j_\ell^2/M_+$ is $1/(4c_s a)+O(a)$ at zero, and for even modes $O(a^3)$. In the sum defining $\mathcal P_T$, subtract $-1/(4c_s a)+e^{-a}$ from the numerator for odd modes. The remaining sums converge to integrals by Riemann summation (after division by $a$, regular at zero and $O((1+a)^{-2})$). The extracted pole gives $-\pi^2/(32c_s l)=-T/9$; the exponential gives $\tfrac12\log(1/l)+\mathrm{const}+o(1)$, cancelling the Gaussian denominator up to a constant by Poisson summation. The same estimates hold for the slightly tilted sampling lines by analytic continuation and uniform decay.

## 6. Contour moves, residues and endpoint orders

We use the initial and final quadratic estimates of sa7 §6.2. Lowercase offset values below are in units of $\lambda$. After (4) the old outer plus axis is at $-b_0$, the reflected central minus at 0. Shift the outer axis to $-\beta,\ \beta=3/2+\delta$, with $\delta>0$ fixed sufficiently small.


There are two types of variable-variable binding. A plus meets a central minus of the same label at offset distance one, either directly or against its mirror. A plus meets another plus across the mirror at total offset distance three. All follow from

$$
M'=I(1+x)+H_3 x^3+O(x^4),\qquad
  H_3=\begin{pmatrix}-1&2\\2&-1\end{pmatrix},\qquad x=e^{-a}.
$$

As in sa7 the coefficients at positive integer offsets are the same-sign interaction orders for the doubled gas, with order $2I$ at zero. For different original letters the direct and mirror factors each have their full ordinary exponents by the half-doubling convention.

One-body and endpoint effects need checking separately. At $y=0,T/2$ in the two charts the high-mode coefficients of $\mathcal B_T$, through offset $3/2+\delta$, are respectively

$$
\frac{1/2-j_R}{M_+}=\tfrac12-\tfrac12 x^{1/2}-\tfrac12x^{3/2}+O(x^2),
\qquad
 \frac{-1/2-j_E-\theta j_W}{M_+}
    =-\tfrac12-\tfrac12 x^{1/2}-x-\tfrac12 x^{3/2}
                +O((1+a)^3x^2).
$$

In each chart the logarithmic order on an offset $t>0$ is minus the coefficient of $x^t$ times the letter sign; at zero use twice the constant coefficient. This rule follows by summing $\sum z^\ell x^{t}/\ell$ with $x=e^{-l\ell}$ (and the inverse powers). Include the self-mirror interaction from (6), of order one at zero and half the diagonal coefficient of $M'$ at twice a positive offset. Hence there are **no additional one-body poles** during the outer plus moves. In order at offsets $1/2,1,3/2$, the net plus orders are $(1,0,0)$ at the origin and $(1,1,0)$ in the endpoint chart.

The central minus has order 2 at zero and 0 in the endpoint chart. The powers of $G_T^{-1}$ on the outer move have no pole since the zero at offset $1/2$ is behind the starting line.

Use the compound notation of sa7 §6.2.1, with all signs reversed. It is convenient to depict a compound at one longitudinal coordinate by using a reflected representative for any incident letter as needed. Its mirror is then automatic. With $\alpha_t$ denoting a minus letter at offset $t$, the possible compounds are

$$
\gamma_J=\alpha_0-\sum_{t\in J}\alpha_t\quad (J\subset\{-1,1\}),
   \qquad -\alpha_{\pm\beta},\qquad
  \delta_*=-\alpha_{-3/2}-\alpha_{3/2}.
$$

All constituents have the same label. The product integrand, including its half-weighted internal mirror pieces, is unchanged by choosing the mirror as representative for a letter. For moving contours one can initially retain the actual original letter and only use reflections as notation for the interactions.

Move the original outer plus contours one at a time at generic points. A plus at $-1$ binds at a central point or its mirror. The same choice cannot be made twice at one center because of a double zero, while the two opposite choices are allowed. Binding across two outer pluses can occur only when one is already at $-\beta$, the second crossing offset $-(3-\beta)$. Use its mirror for the second member, giving offsets $-3/2-\delta,3/2-\delta$ to be translated jointly by $\delta$ at the end. In any further outer move the would-be binding to an already bound outer pair is cancelled by an aligned zero at the other end of that pair. No other poles are crossed. These are precisely the ordinary elementary orders in the doubled picture. During translation of an outer pair, interactions with other outer pairs at endpoint alignment have total order 2 for equal label or 4 for different labels, with nonnegative aligned order also against a single unbound outer letter. The central compounds stay at noninteger separations from the moving pair.


At generic points all residues are simple in the additive coordinate. Alignment order of two central compounds of one label is $2-|J|-|J'|+2|J\cap J'|\ge0$, across labels zero. For mirror interaction use $-J'$ instead. When a compound meets its **own** mirror, the quadratic order is half the corresponding alignment order. Thus for $\gamma_J$, $|J|=0,1,2$, these orders are $1,0,1$, and adding the boundary terms gives

$$
\begin{array}{c|ccc}
 &0&1&2\\ \hline
 y=0 &2&1&2\\
 y=T/2&0&0&2
\end{array}.
$$

For $\delta_*$ the base order one is increased to two in both charts. During its last translation the two one-site factors are regular by the above check, and the remaining cross-mirror factor approaches a double zero rather than a pole. Thus no extra singularity is hidden at a fixed point of the reflection. The generic contour identities apply under integration, without differentiated residues or endpoint indent contributions. Terms of order $L$ have at most $\exp(O(L\log(L+2)))$ combinatorial cost, since a move branches into at most $O(L+1)$ choices. The identity keeps the usual oriented residues, including the factorials of the initial expansions.

At the final offsets the sources multiply exactly as in sa7, using $G(v-\lambda)G(v+\lambda)=G(v)$ and $G(v-3\lambda/2)G(v+3\lambda/2)=1$. With exponent $2m_X$, an empty-J central particle has $G_{T,0}$, a singleton-J particle $\{t\}$ has $G_{T,-t}$, and a double-J particle or $\delta_*$ has one. A remaining free outer particle has $G_{T,\pm\beta}^{-1}$, with subscripts denoting the offset in units $\lambda$. Call the empty and singleton cases good. All other particles have strictly positive scalar charge, and every good particle has charge $-1$ or zero.


## 7. Absolute convergence and operator justifications at fixed period

For a fixed sufficiently large real $T$, both before and after the boundary rotation the deformed streams at small $\epsilon_1$ and $b_0$ have a negative quadratic bound in the total order $L$ of the gas:

$$
\exp\big(-c_T L^2+O_{T,N}(L\log(L+2))\big).
$$

Here are details on using the initial-stream calculation of sa7 §§6.2.2–3. In the old case take the doubled list with **opposite** mirror signs, giving the original matrix $M$, on rows $\pm\epsilon_1,\pm b_0$. There is total zero charge in both components. The integer momentum sum on these shifted rays contributes to log-modulus at most

$$
\omega(\Im D)^2/(4\lambda)+O_{T,N}(1+L)
$$

by completing the square over $h$ in §3. This quadratic is exactly the missing regular zero-mode correction from the original leading $P_d/(2a)$ pole of $M$. Indeed in the zero form $\Xi(p;t)/p$ of sa7, with the original $M$ replacing $M'$, the continuation of that pole contributes $\lambda t^2P_d/4$ for offset difference $t$. After multiplying by $-\omega/4$ (half-doubling), summing pairwise $t^2$ gives $\omega(\Im D)^2/(4\lambda)$ as claimed. In the new case the doubled signs agree, the pole channel has zero total and dipole, and the regular difference-channel zero mode is explicitly included in (6). The folded logarithms entering the form account for the zero-mode changes from crossing singular offsets, just as in sa7.

In each case the strictly positive initial-stream forms of sa7 §6.2.2 apply on the doubled rows. Each row-label has fixed sign. For the new list on rows $0,\pm b_0$, treat any self-mirror singularity at the central endpoint together with the linear factor, as in §6: its total order is nonnegative.

After smearing as in sa7 §6.2.3 (see also §8 below), one has the usual $O_T(L\log(L+2))$ upper comparison including finite parts. The quadratic controls the sum of squared bin counts, hence $c_T L^2$ by Cauchy–Schwarz on the fixed circle. All remaining sources are bounded per letter there. The same proof applies to central series alone with finitely many outer points fixed at generic locations away from central collisions. Fixed positions may contribute $O_T(L)$; the central zero charge in the pole channel need then only hold up to a fixed amount, costing at most the same linear error. These estimates justify summing the coefficientwise contour deformations.

For clarity about the operator action, at fixed period the left boundary is exponentially damped: it remains a Hilbert vector on multiplying by $e^{\epsilon H}$ on the right for small positive $\epsilon$. Indeed $\|r_\ell\|\le e^{-c\ell\omega\lambda}$ by sa7, and the linear coefficient $\ell_\star$ is exponentially decreasing at large level; the momentum weights are Gaussian. The right boundaries on either side of (4) are Hilbert vectors after arbitrary small positive damping by $e^{-\epsilon H}$ on the left. Both facts also follow by the displayed Gaussian contraction. Shell norms of $e,f$ are $O(\sqrt{1+H})$ by sa7 §6.1.3, so their exponentials admit the same arbitrarily small damping loss. For strict radii near one inside this energy budget, each field matrix between shells has its usual radius power. More specifically $e^{(t-\epsilon)H}X_\pm(e^{t+i\theta})e^{-(t+\epsilon)H}$ is bounded for any $\epsilon>0$, by the creation and translation estimates there. Put increasing energy weights between fields, straddling their negative log-radius positions, using a final negative weight to damp the right boundary. With spare strict gaps the matrix-element expansions converge absolutely. Thus near the central axis the integrated powers are exactly the shell zero-mode powers; the exponential identity (4) applies with any fixed finite list of outer points in this starting region.


Move the central reflected minuses to the middle, first at generic nearby fixed outer positions. There is no intervening pole by §6. Continue the scalar identity in these finitely many outer positions, keeping outer-to-central distances in real part positive and below one offset unit, and taking generic imaginary coordinates to avoid individual poles. This continuation uses the central-series estimates above, with the old central rows kept at $\pm\epsilon_1$ and new central row at 0. For the new central move the individual contour identities at fixed power suffice, with convergence of the two summed sides furnished by shell estimates initially and by the central-stream bound after the move. Hence the identity extends to the desired outer axes, where the full summability bound permits integration and summation over their orders. This proves the real-period reflection (5). The further moves of §6 are applied coefficientwise with convergence of the final result supplied next.

## 8. Uniform estimates in the scaling window

Take

$$
T=B+i b',\qquad B=(2/\nu)\log N,\qquad |b'|\le C,
$$

allowing also bounded real shifts. Here $C$ is any fixed constant, in particular larger than $3\pi$. Begin at real $T=B$. In the charge estimates below a particle may be a compound. Let $s_i$ be its longitudinal coordinate in $[-B/2,B/2]$, $d_i=B/2-|s_i|$, $r_i$ its total scalar charge, and $n_j$ the counts in bins of lengths comparable to one on the circle. Counts can use either representative for a compound, provided one also includes its mirror in the quadratic comparison. The following upper bound on the log modulus after (5), including combinatorial and contour constants, will suffice:

$$
C_1 L\log(L+2)-c\sum_j n_j^2
       -c\sum_i d_i-c\sum_{\rm good} e^{\nu d_i}.                \tag{9}
$$

All constants may depend on the fraction bounds, offset choices and compact parameter ranges.


**Quadratic part.** Use the doubled list with equal mirror signs. Its charge form is exactly half that of sa7 §§6.2.2–3 with signs reversed, zero twist and zero symmetric first moment. It has the required paired amounts at $\pm3/2$, the noncentral row signs agree, and the symmetric total is zero. In particular the subtracted cross-label Schur term is still nonnegative when integrated. The proof there leaves coercive control of the bin squares and permits retaining $1-\epsilon$ of the common low-frequency pole smeared by a fixed smooth nonnegative compactly supported even probability $h_R$ of sufficiently large scale. Take e.g. $\epsilon=1/4$. In the present real-even doubled coordinates the resulting upper bound for the quadratic log is

$$
-c\sum_j n_j^2-\frac{1-\epsilon}{c_s\omega\lambda}
      \sum_{\ell>0}\frac{|\widehat k(\ell\omega)|^2 q_\ell^2}{\ell^2},
 \qquad
 q_\ell=\sum_i r_i\cos(\ell\omega s_i),                             \tag{10}
$$

up to the finite-part and smearing losses below. Here $k$ is $h_R$ convolved with the smoothing kernel. The coefficient uses the half factor in (6) and
$\|P_s\sum_{\rm doubled} R_i e^{i\ell\omega s_i}\|^2=2q_\ell^2$.

**Boundary term.** Apart from endpoint logarithms with bounded coefficients and $O(L)$, the real part of $\sum_i\rho_i\mathcal B_T(v_i)$ on these rays is

$$
-\frac{1}{c_s\omega\lambda}\sum_{\ell\ {\rm odd}}
                          q_\ell/\ell^2 .                        \tag{11}
$$

Indeed $j_\ell=-1_{\ell\ {\rm odd}}/2+O(a^2)$ at zero and the offset cosines there change the pole only by $O(a)$ after division by $M_+$.


Here are more explicit regularity details for this comparison and the continuation later. Write $j_\ell/M_+=g_0(p)+(-1)^\ell g_1(p)$ by separating the two summands defining $j_\ell$, and set $\sigma_0=-1/(4c_s\lambda),\ \sigma_1=-\sigma_0$. Let $b_i$ have Fourier transform

$$
2\pi\left(g_i(p)/p-\sigma_i/p^2\right).
$$

The right sides are even and regular at zero. On the real circle the boundary term for a plus letter, after dropping the constant $\pi B/(16c_s\lambda)$ which cancels on the signed list by neutrality, is the sum of

$$
-\frac{\pi}{4c_s\lambda}(B/2-|s|)
  +\sum_{j\in\mathbb Z}\big[b_0(s+jB)+b_1(s+(j+1/2)B)\big]
  -(\widehat b_0(0)+\widehat b_1(0))/B .                          \tag{12}
$$

This follows from Poisson summation and the odd-mode cosine sum. The last mean cancels by neutrality. As with the kernel $k_T$ in sa7 §6.2.4, the functions $b_i$ decay exponentially at infinity, together with derivatives, and continue on either half-plane of the spatial argument with exponential decay when its imaginary part is bounded. Indeed shift the inverse Fourier integrals, whose $O(1/p)$ tails can first be integrated by parts, across the poles on an imaginary arithmetic lattice. The rational hyperbolic functions have bounded-order poles with principal parts of at most polynomial growth (the marker adds $p^3$); the resulting exponential series converges on closed subregions away from the imaginary axis. Near the imaginary axis, the corresponding signed linear term in (12) restores the subtracted double pole at zero. From the high-frequency expansions of §6, subtracting just the stated logarithms leaves an analytic function through $|\Im s|<(3/2+2\delta)\lambda$ when $\delta$ is small. This follows by the exponentially converging transform of the second derivative, as for the pair kernels in sa7.


**Smearing with a size-independent loss.** In (10)–(11) we need $O(L\log(L+2))$, without $\log B$. Take the circular Poisson kernel of width $\rho=(L+2)^{-4}$, truncated at a sufficiently small fixed distance $a_0$ and renormalized, and use this nonnegative even kernel on each elementary row. This is the smoothing kernel in (10). It also preserves the coercive bin bound by the same bump comparison as in sa7 §6.2.3. We give the error details.

* Away from coincident logarithms, all final offset pair kernels have bounded derivative uniformly in B, after removing a fixed multiple of $L_B(s)=\log|1-e^{i\omega s}|$ for any such singularity. This follows directly by using the continued $k_T$ formula of sa7 §6.2.4 with the nearest image, or subtracting the Fourier quadratic to use a periodic representative; the quadratic has bounded derivative on a period. Equivalently, on the real circle the original Fourier kernel has only the logarithms identified by its limiting folded high-frequency coefficients; the remaining periodic form differs from the nearest $k$ by bounded-derivative image tails and a polynomial with bounded derivative. The first absolute moment of the truncated kernel is $O(\rho\log(1/\rho))$.
* For a log singularity the full twice-smeared kernel is $\log|1-e^{-2\omega\rho+i\omega s}|$, at least $L_B(s)-\omega\rho$. Passing to truncated smearing loses at most $C\rho\log(1/\rho)$ in this lower bound, uniformly in B. Indeed the removed part of the full two-sample distribution has mass $O(\rho)$ and density at most $C\rho/(1+|t|_B^2)$. For the density use domination by the full Poisson convolution outside $a_0/2$, and the $O(\rho)$ sup bound on an individual tail inside. The excess of $L_B(s+t)$ over the full smeared value at $s$ is at most $C+\log(1+|t|_B/\rho)$ by the triangle inequality.

  This proves the claim upon integrating the removed part and renormalizing. At zero, twice-smeared $L_B$ differs from its additive finite part $\log\omega$ by $O(1+|\log\rho|)$: the upper bound follows from bounded support and the lower bound from the comparison just given.
* Collect all interactions between two compounds first, separating direct and mirror arguments. The alignment orders of §6 are nonnegative, so the one-sided log inequality applies. Internal binding and diagonal finite parts cost $O(\log(L+2))$ each. For one compound versus its own mirror the comparison may involve a log of twice its coordinate, singular at the two endpoint charts. The boundary factors in (12) can have an opposite log. In a fixed chart use $\log|s-s_0|$ with the actual endpoint $s_0$, combining both terms **before** estimating. Their net order is nonnegative by §6. The quadratic self-mirror coefficient itself is nonnegative, and its smeared log minus its local regular constant is bounded below by $-C(1+|\log\rho|)$. Thus the original combined log is bounded above by the smeared quadratic log plus $C(1+|\log\rho|)$ in that chart, discarding the regular part of the one-body factor except for (11). The same statement holds off the charts by regularity. This comparison uses additive local logs, so any $\log\omega$ in $L_B$ is subtracted on both sides.
* Summing gives at most $C L\log(L+2)$, as $L^2\rho\log(1/\rho)$ is bounded.

**Confinement from integer charges.** Define the integer staircase $H(t)=\sum_{|s_i|\le t}r_i$ for $0<t<B/2$, using the odd periodic extension for convolutions. By neutrality, $q_\ell=\ell\omega\int_0^{B/2} H(t)\sin(\ell\omega t)\,dt$. Hence (10)–(11) add, besides the bin term, to


$$
-\frac{\pi}{2c_s\lambda}\int_0^{B/2}
          \big[(1-\epsilon)(k*H)^2+\tfrac12 H\big]\,dt .
$$

The bounded first moment of $k$ gives $\int |k*H-H|\le C L$ by total variation. For an integer $j$ and a real $x$, $x^2\ge |j|-2|x-j|$ (use $x^2\ge 2|x|-1$ if $j\ne0$). With $\epsilon=1/4$ this yields at most $-c\int|H|+O(L)$. Every nongood particle has charge at least one, so

$$
\sum_{\rm nongood} d_i\le \int_0^{B/2}|H|+\sum_{\rm good} d_i ,
$$

using $\int H=\sum_i r_i d_i$. Meanwhile the volume source costs at most $O(L)-c\sum_{\rm good}e^{\nu d_i}$ by §6 and the bound $\Re\cos(\nu v)>0$ on the good offsets, with $2m_X\asymp N$. In detail the real logs there are strictly negative of order $e^{-\nu |s|}$ on the tails and bounded above by a negative constant on compact portions, and $N e^{-\nu B/2}\asymp1$. This proves (9) on straight lines at real periods.

## 9. Complex periods and local limits

Use the bending of sa7 §6.2.4, chosen odd in $s$ and with a fixed translated shape at either end. Thus replace $s$ by $s+(T-B)\chi(s)$ with $\chi(\pm B/2)=\pm1/2$, continued with lift one per period. Take $\chi=0$ off fixed end regions and its derivative sufficiently small for the indicated compact range of $T-B$. This is compatible with every mirror operation.


At bounded complex shifts, reparametrize first by actual real coordinate and compare with that real period. The imaginary change of any longitudinal separation, including its period translates and comparisons with endpoints, is at most $\epsilon'$ times its absolute real value. The real part of each continued signed linear term is unchanged. For the other pair kernels the comparison of sa7 §6.2.4 costs $C\epsilon'\sum n_j^2$: indeed at each difference $s$ including images the cost is $O(\epsilon'(1+|s|)e^{-c|s|})$, by the analytic tails and local shifted logs, also for finite parts since separations change by a relative $O(\epsilon')$. The doubled direct and mirror lists obey the same comparison. The analogous estimate for (12) costs $O(L)$, using bounds on the full complex difference where $\theta$ is complex. These losses are absorbed in (9) by taking $\epsilon'$ small. The volume-source estimate away from the end regions is unchanged apart from bounded errors per letter from the other images. Inside the end regions, all image tail logs multiplied by $N$ cost $O(1)$ since their real longitudinal distances are at least $B/2-O(1)$. This proves (9) throughout a complex neighborhood covering the required nome circle.

The estimates give absolute summability, uniformly in B. In fact at least one half of the particles are good by neutrality and there are at least $L/3$ particles. If half of the good ones have $d_i\ge(2/\nu)\log(L+2)$, their source bound alone costs $-cL(L+2)^2$; otherwise at least $L/12$ particles are in $O(\log(L+2))$ end bins, giving $-cL^2/\log(L+2)$ from bin squares. Reserve the $-c\sum_i d_i$ term to integrate with bounded cost per particle. This proves normal convergence of the series. In particular it justifies continuation of the reflection and the contour moves: for fixed N each parametrized integral is holomorphic, and at real periods the identities already hold. The aligned logarithmic orders remain valid since the same lifted bend is used for all coincident constituents.


Now take $N\to\infty$, $m/N\to a_*\in(0,1)$, at fixed $T-B$ in this range. Then $\mathcal J_T$ in (5) has a limit, locally uniformly in $\theta$. To see this first restrict to bounded order and bounded distances $d_i$, with a uniformly vanishing tail cost by (9). Use the endpoint chart $s=B/2+t$ modulo the period. For any fixed bounded tuple of $t$'s the continued separation and sum kernels and their binding finite parts have limits by the image formulas. For the quadratic term one may lift both members of every mirror pair near the same endpoint, with offsets and longitudinal positions opposite relative to the endpoint, so the doubled first moment still vanishes. The signed linear terms use finite separations, and nonlocal images decay. For the boundary term use (12), in which the piecewise-linear part is now bounded and converges, and only the nearest endpoint remainder survives. Similarly the powered $G_T$ factors converge: the two nearest image tails have leading exponentials $\exp(-\nu(B/2+O(1)))$, with $N\exp(-\nu B/2)=1$ and fixed complex offsets. The analytic tail series of $\log G$ therefore gives a limit of the logarithm after multiplication by $2m_X$. There are no unspecified branch choices in this argument: the signed products start on the physical axis with the phases of §4, and continuation to final streams uses the local meromorphic factors and integer orders of §6. At fixed generic longitudinal positions the continuation paths can be taken in fixed compact sets of **relative** coordinates; simple binding residues take the same limits by removing the indicated local factors. The oriented contour coefficients and the Jacobians have limits as well. This gives convergence at a.e. tuple at each fixed order, and (9) yields the claim by dominated convergence. The same argument applies uniformly for the compact sets used in extracting coefficients, or one may simply use the uniform bounds there and dominated convergence again.

## 10. Coefficient extraction

Define the holomorphic functions at $q_T=0$


$$
\mathcal F_{mn}(q_T,\theta)
      =N^{-5/48}\exp(-A_T-NB_T)\, Z_{mn,T}(\theta).
$$

On $q_T=N^{-1/4} e^{i\alpha}$, $|\alpha|\le\pi$, take
$T=(2/\nu)\log N-3i\alpha$. By (5), (8) and §9 the functions are uniformly bounded there and have limits for each fixed $\alpha$ whenever the aspect fraction converges. The same holds for $\partial_\theta$ at zero by local uniformity. Cauchy extraction on this circle gives existence of

$$
\lim N^{-3/4}[q_T^3]\partial_\theta\mathcal F_{mn}(q_T,0).
$$

On the other hand (3) and (7) identify the expression in this limit as

$$
N^{-3/4}\left(Y_{mn}/Z_{mn}-N b_*\right)
             N^{-5/48}e^{-A_\infty} Z_{mn},
 \qquad b_*=[q_T^3]\partial_\theta B_T .
$$

The coefficient $b_*$ is independent of $m,n$. Finally

$$
e^{-A_\infty} Z_{mn}=
 \frac{p_{2N}(1^{2N})}
      {[2(2+d)/3]^{N(2N-1)}(2/3)^N}
$$

by the explicit vacancy factor. By the strengthened determinant estimate (sa7 §7 with the constant-level comparison in [pfaffian.md](pfaffian.md)) this divided by $N^{5/48}$ tends to a strictly positive constant. Subtracting the two resulting limits cancels $b_*$ and proves (1).

This is a finite-cylinder profile statement. Passing from it to an infinite half-plane needs separate uniform tail and finite-circumference control.
