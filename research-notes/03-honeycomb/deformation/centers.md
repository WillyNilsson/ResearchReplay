# Two shifted centers on the periodic half-cylinder

Working notes, extending folded.md and reflection.md. All angles in radians.
For the paired lists use centers $0,\delta$ on $X,Y$. Thus each $r\in X$ supplies two sites $r,-r$ and each $s\in Y$ supplies $\delta+s,\delta-s$. Pair bras still use $r,s$, unchanged. Set $E=e^{i\delta}$, $L=(e^{2iV_j})_{1\le j\le 2N}$ on this shifted unpaired list,

$$
D=p_{2N}(L)e^{-i(2N-1)\sum V_j},\qquad
 J=L^\top H^{-1}\mathbf1,\quad
 H_{ij}=\frac{L_j^2-L_i^2}{L_j^2+\sqrt2 L_iL_j+L_i^2}.
$$

In the gas replace each $p_j(w)^2$ of $g_1$ by
$p_j(w+\delta)p_j(w-\delta)$, leaving all other formulas the same. Denote by $C_X,C_Y$ the sums with $W$ confined to the indicated block. Put
$A_X=4(1+d)\sum_{j\in X}x_j-C_X/D$, and similarly $A_Y$.
The exact identities proved below are

$$
\sum\Phi=D,\qquad 2\mu E S=A_X+E^2 A_Y-2J.             \tag{1}
$$

At homogeneous $X,Y$ and real $\delta$, (1) gives

$$
\mu S=\cos\delta\, (2N-Y_{mn}/(2Z_{mn}))-\Re(E^{-1}J).
$$

Here $Y_{mn}$ denotes the total marked term in reflection.md and $Z_{mn}$ its unmarked counterpart, both with the shifts below.


## Reflection of the shifted gas, $\delta$ real near zero

Use $\alpha=\delta/\lambda$. All formulas are unchanged except for the following replacements.
The homogeneous cross vacancy $16$ becomes $16\cos^4\delta$. In letter sources replace $V(v)^2$ by $V(v+\delta)V(v-\delta)$. Replace $K_1(v)$ by the product of its unsquared trigonometric ratios at $v\pm\delta$. These identities follow from the same ratios as in §1 of reflection.md. Thus Fourier entries $M_{AB}$, $M_{BA}$ and the associated $-\log V$ coefficients acquire exactly the common factor $\cosh(\alpha a)$. The winding and singularities on the source contour do not change. Explicitly

$$
M_\pm=\frac{(2\cosh a-1)(\cosh3a\mp\cosh(\alpha a))}{\sinh4a},
 \qquad c_s=(9-\alpha^2)/8.
$$

The source matrix remains $M g$, with $g$ unchanged. In particular every powered $G$ factor on the reflected side, including its exponent and all phases, is unchanged. The $M_-$ leading pole is unchanged as well.

For the scalar prefactor, $A_T$ changes but is still regular in $q_T$ by exactly the same simple lattice pole argument, with $M_{AB}$ multiplied by an entire factor bounded along the imaginary axis. No explicit $A_\infty$ will be needed. $B_T$ is unchanged, and $b_*=4$ by the first pair of alternating residues at $a=\pm i\pi/4$.


Here
$\det M=(2\cosh a-1)^2\sinh((3+\alpha)a)\sinh((3-\alpha)a)/\sinh^2(4a)$.
Thus the two linear terms in the log of $\mathcal P_T$ are

$$
T/4+T\alpha^2/[9(9-\alpha^2)],\qquad -T/(9-\alpha^2).
$$

Indeed the determinant change uses
$\int_0^\infty\log(1-e^{-2ka})\,da=-\pi^2/(12k)$,
and the static term is $-T/(8c_s)$.
Their sum remains $5T/36$, with a continuous nonzero limiting prefactor by identical remainder bounds.

Fix the final offset $\beta=3/2+\kappa$ of reflection.md §6, with $0<\kappa\ll1$, and assume $|\alpha|\ll\kappa$. The high-frequency matrix $M'$ has the same diagonal orders through offset 3. The only change through $2\beta$ is the replacement of $2x^3$ in its off-diagonal by $x^{3-\alpha}+x^{3+\alpha}$, $x=e^{-a}$, with uniformly exponentially smaller remainders. There are thus **two shifted cross-label zeros** in place of each order-two one. No pole or binding type changes, and the one-body orders are unaffected. Aligned $\delta_*$'s of distinct labels have no forced cross zero now, which causes no pole. All moves and residues still apply.

The coercivity proof of sa7 §6.2.2 continues to hold as follows. In the initial contour estimates first fix the offsets, then perturb by $\alpha$. Near zero the forms after removing the leading pole depend continuously after division by $a$, including at zero, and their fixed zero-mode subspaces are unchanged. At high frequency no changed offsets are close enough for a nonuniform interaction. This preserves the strict bounds including the compact intermediate range.


In the final forms the odd block on $1,\beta$ is treated exactly the same way, since the used separations stay a fixed positive distance from 3. The same-label even Schur block is unchanged, as the diagonal entries of $M$ and the same-label orders through $2\beta$ are unchanged. The removed cross-label Schur block becomes

$$
\frac{(2\cosh a-1)\cosh(\alpha a)P_tP_u}{\sinh4a}
       -\tfrac12\sum_{\pm}\sinh(a(t+u-3\pm\alpha)_+).
$$

Its inverse-transform sign after dividing by $p$ follows as in sa7, replacing each $i=t,t-1$ by $i+\alpha,i-\alpha$ averaged, omitting $i=0$ which contributes zero. Indeed every shifted positive $i$ and unshifted $j=u,u-1$ satisfy $0<i<2,\ 0\le j<2,\ i+j<3.16$, hence $d_0\ge c_0,\ c_0+d_0\ge0,\ c_0\ge-.8$ in the cosine test there. Only $i=t,\ j=u$ before shifts can need the folding correction. The completion coefficients are uniformly bounded. Consequently the retained-pole assertion holds uniformly as well.

When $\alpha$ is irrational, a tail estimate using an infinite ladder of imaginary poles with polynomially bounded coefficients is unnecessary. Use rotated Fourier contours for $k,b_i$, the regular parts in reflection.md §§8–9. On the spatial half-plane $\Re s>0$, after writing the transform with $e^{ips}$, turn both half rays into the upper half-plane by any angle strictly less than $\pi/2$, with finite segments adjusted inside a pole-free neighborhood of zero. The only possible poles are on the imaginary axis.


For real positive $s$ the deformation is justified by $O(1/|p|)$ decay on these fixed sectors; all sufficiently tilted rays then give the analytic continuation on each compact subset of the spatial half-plane by exponential convergence. Starting the contour on a small positive horizontal shift before tilting proves exponential tail decay with derivatives on bounded imaginary ranges, uniformly for small $\alpha$. Negative real parts are symmetric. The finite-strip local logarithm arguments use just the high-frequency expansions already given.

A minor uniformity point near the moving cross zeros is useful. On the final lines the formerly aligned double zero gives two separate local log terms $\log|s\pm i\lambda\alpha|$ up to smooth uniformly bounded-derivative parts. The same upper smearing comparison of reflection.md applies to these logs, replacing $L_B$ by $\log|1-e^{-\omega\lambda|\alpha|+i\omega s}|$. Indeed Poisson smearing adds its width to the nonnegative imaginary displacement, so both the full comparison and the excess upper bound for truncation remain valid uniformly. The relative change of either local factor under bending is still $O(\epsilon')$. There is no cross-label diagonal finite part. This gives (9) of reflection.md uniformly, as well as continuity of the endpoint limit in $\alpha$ and local analyticity in the aspect fraction.

Finally Cauchy constant extraction applied to $\mathcal F_{mn}$ gives convergence of $N^{-5/48}e^{-A_\infty} Z_{mn}$, with limit continuous on each compact interior range of aspects for small $\alpha$. This is positive at zero, hence bounded away from zero in modulus for sufficiently small shifts. The same third-coefficient extraction therefore gives convergence of $N^{-3/4}(Y_{mn}/Z_{mn}-4N)$. Together with (1) and the general large-$N$ formula for $J$, this gives a kinked cylinder limit for each sufficiently small $\delta$ and macroscopic split as above.


## Exact proof of (1)

Use folded.md and the spin and Pfaffian computations in ../positivity/delta.md. We may assume real generic pair angles and purely imaginary $\delta$ sufficiently close to zero in reality and projection tests. Identities at general values follow by continuation. In changing $\delta\to-\delta$, $D,S$ are unchanged by reversal, negation, cycling and permutation of pairs inside each block. This holds for normalized spin contractions since each admitted cap configuration contributes one surviving arc or zero, as in qcross.md. The gas is manifestly even in $\delta$. Write $J^\vee$ for the value of $J$ after this change, equivalently at $L^{-1}$.

**Symmetry and reductions.** Each bra uses the same relative spectral angle and the braid arguments inside a block have not changed. Hence $DS$ has all polynomial, symmetry and same-group reduction properties of folded.md, with the corresponding scalar factors for displaced slots. They also hold for the unmarked gas. Indeed in all three spectator identities of §3 there, the $g_1$ identities are products of squares on both sides. Take the corresponding unsquared identities up to sign, and multiply them at $w+\delta,w-\delta$. The signs cancel. This preserves all pole cancellations, and gives exactly the shifted spectator scalars for same-group reductions by sa7 (5.3), since the paired spectator slots now have offsets $\pm v+\delta$. For single deletion use $p_5(b-w)=p_6(w),\ p_6(b-w)=p_5(w)$ to handle the reflected slot, or their common sign variant modulo $\pi$.


The individual-degree and two-site clustering argument for the unmarked gas is unchanged apart from

$$
\chi=E^2+E^{-2}+\xi+\xi^{-1}
$$

in place of $2+\xi+\xi^{-1}$. In detail take new sites $r\in X,\ v\in Y$ with exponentials $R,\xi R$ and fixed ratio, writing $M$ for the combined old size. After division by $\mathcal L=(\xi R^2)^{2M+2}$, terms with equal labels on these sites survive, with coefficients $\chi,-ih\mu^2$ for labels $0,h=\pm1$, respectively. Indeed the leading large-small interaction phases remain unchanged and cancel at equal labels. For these labels the relevant $g_1$ at $v-r$ is either the shifted $p_4$ product or one. Equivalently use (4) below. This matches the Pfaffian limit $\chi D$ in delta.md (9). The same balanced multiaffine uniqueness as in folded.md now proves $\sum\Phi=D$, since a fixed nonreal $\xi$ near $q^{-3}$ suffices for the clustering test. Reality of the gas for real angles and imaginary displacement follows by conjugation of the real trigonometric ratios with the shifts interchanged.

For $A_X,A_Y$, use $W(h,z)=2d(x+\cos(2r-2h\lambda))$. The marked correction $2(1+d)(z+z^{-1})-W$ has value zero on a singly deleted label, zero sum on a doubly deleted pair, and adds under a merge, by the cosines checked in ../positivity/oneblock.md. It preserves all pole cancellations: the additive sum agrees on the two cancelling labels at each pole, in particular on $(-,+),(0,0)$ at a same-block distance $\lambda$. Thus the normalized $A_X,A_Y$ follow exactly the reduction rules of $S$.


By delta.md §4, $J$ follows the same rules as well, and each individual degree of $DJ$ is at most $2N$. The maximal degree in $D(A_X+E^2 A_Y)$ is also $2N$; its would-be extra leading coefficient cancels against $2DJ$, since for one pair at center $p$ tending to infinity the marked leading term is $4e^{2ip}x$ while $J\sim2e^{2ip}x$. Consequently

$$
\widehat S=(A_X+E^2 A_Y-2J)/(2\mu E)
$$

has the required degree $2N-1$ after multiplication by $D$. It remains to check the cross asymptotics for the balanced step.

**Single-site coefficients.** All quantities in this calculation refer to the old lists $X,Y$, normalized by the old $D$ when gas expectations are used. Write

$$
U_X=\sum_X(z_j+z_j^{-1}),\quad
 M_X=C_X/D=2(1+d)U_X-A_X,\qquad
 C=\tfrac12(E^2+E^{-2}),
$$

and similarly for $Y$. The first relative coefficient of $D$ at an added paired site of exponential $R$ in block X, i.e. the coefficient of $R^{-1}$ after division by $D R^{2M+1}$, is

$$
D_1^X=2(1+d)(U_X+C U_Y)-d(J+J^\vee).
$$

For Y it is
$D_1^Y=2(1+d)(U_Y+C U_X)-d(E^{-2}J+E^2 J^\vee)$.


Indeed in the first case order the small and large slots before the old block. Their skew rows against the old block are
$\mathbf1^\top-dR^{-1}(L^{-1})^\top+O(R^{-2})$
and $-\mathbf1^\top+dR^{-1}L^\top+O(R^{-2})$.
The $2\times2$ Schur correction gives $-d(J+J^\vee)/R$, while the scalar prefactors give the term $2(1+d)(U_X+C U_Y)/R$. In the second case first recenter by dividing all slot variables by $E^2$.

Keep $\delta_h,\gamma_h,\beta_{th},F_h,e_j$ from folded.md §5, including $\delta_\pm=-(1+d/2)\pm i d/2$. For each large-small interaction the $1/R$ correction in that section is simply multiplied by $C$ when the blocks differ. The two shifts replace $2q^j$ in the expansion of a squared $p_j$ by $q^j(E^2+E^{-2})$. Thus put

$$
P_h^X=\gamma_h(M_X+d C M_Y)+\beta_{0h}U_X+C\beta_{1h}U_Y,\qquad
 P_h^Y=P_h^X\ \text{with the groups interchanged}.
$$

Define $R_\sigma$ by the insertion in folded.md §5, now divided by the old $D$. Adding a single new pair to either block gives

$$
\mu\begin{pmatrix}Q&Q^{-1}\\Q^{-1}&Q\end{pmatrix}
 \binom{R_+}{R_-}
 =\binom{D_1^X-\delta_0-P_0^X}{D_1^Y-\delta_0-P_0^Y}.           \tag{2}
$$


**Two-site coefficients.** Take the new angles $r,\ s=b-\delta-r$ as in delta.md §3. In the gas use $v=-s$ by evenness, giving $v-r=\delta-b,\ \xi=q^{-3}E^2$. At the induction step assume (1) at smaller sizes at both shifts, so

$$
2J=A_X+E^2A_Y-2\mu E S,\qquad
 2J^\vee=A_X+E^{-2}A_Y-2\mu E^{-1} S.                           \tag{3}
$$

As in folded.md §5, take

$$
\begin{split}
 c_{hk}&=F_h F_k\,g_{1,h,k}^{\delta}(\delta-b)\,
 Q^{-(2+hk)(h+k)}\,\xi^{hk-k^2},\\
 a^*_{hk}&=2(1+d)(1+E^2\xi)-a_h-E^2\xi a_k,\\
 t_{hh}&=c_{hh}(P_h^X+\xi^{-1}P_h^Y+(1+\xi^{-1})\delta_h),\\
 t_{hk}&=c_{hk}R_{h-k}\ \ (|h-k|=1),\qquad t_{hk}=0\ \ (|h-k|=2),
\end{split}                                                     \tag{4}
$$

where the superscript on $g_1$ indicates the shifted product. The coefficients $c_{hh}$ are $\chi$ at zero and $-ih\mu^2$ otherwise. Write

$$
T=\sum_h c_{hh}a^*_{hh},\quad D_1=\sum_{h,k}t_{hk},\quad
 K=\sum_{h,k}a^*_{hk}t_{hk}.
$$


Here $D_{\rm tot}/(\mathcal L D)=\chi+D_1/R+O(R^{-2})$, since the entries $h,k$ contribute at order $R^{-(h-k)^2}$, and the combined large exponential $z_r z_v$ in the second interaction factor has no relative correction of order $1/R$. The extra mark on the two large sites has value $R a^*_{hk}+O(R^{-1})$. Thus

$$
2\mu E\widehat S_{\rm tot}
   = A_X+E^2 A_Y +R\,T/\chi + K/\chi-TD_1/\chi^2
                  -2J_{\rm tot}+O(R^{-1}).
$$

Use $J_{\rm tot}$ from delta.md (8). Substituting (2)–(4) now gives

$$
\widehat S_{\rm tot}= V+S+B\left[
   \frac{\mu E}2 (A_Y-A_X)+(q-1-E^2(q^{-1}-1))S\right]+O(R^{-1}),   \tag{5}
$$

with precisely $V,B$ in delta.md §3. For an exact algebra check run centers-cert.py. It compares the leading coefficient and all six coefficients on $1,U_X,U_Y,A_X,A_Y,S$ using rational functions of $E$ over the 16th cyclotomic field. This finite identity does not require independence of these six quantities.


For $E$ real near one the square bracket in (5) has imaginary part $(1+E^2)S/d$, as required in delta.md (7). Thus the multiaffine uniqueness argument there proves (1), including the first balanced size. In doing induction, the unbalanced cases follow solely from degree and same-group reductions, and the empty case is immediate.

Finally compare (5) with the full spin formula delta.md (6), after establishing (1) at all sizes. Using the transport identity delta.md (5) gives separately

$$
L_X=\tfrac{\mu}2 A_X+(q^{-1}-1)E S,\qquad
  L_Y=\tfrac{\mu}2 E A_Y+(q-1)S.                                \tag{6}
$$

Indeed the two equations determine $L_Y-E L_X,\ L_X+E L_Y$, and $-\mu^2=q+q^{-1}-2$. This last statement is an additional current identity, independent of the contour analysis.


## The geometric displacement $\delta=\lambda$

The reflection proof also works at $\alpha=1$, corresponding to a $60^\circ$ change of physical strip direction. This section uses the denominator theorem of ../deformation/sector-J.md.

First, the Pfaffian theorem and the nonzero limit for $\alpha$ near zero imply the exact matching

$$
e^{A_\infty} L_{mn}
   =(2/3)^N\, b(0)^{\binom{2m}{2}+\binom{2n}{2}} b(\delta)^{4mn},
$$

where $L_{mn}$ is the displaced vacant factor and
$b(t)=(\cos(2t)+1/\sqrt2)\tan(4t/3)/\sin t$.
Indeed the logarithmic difference is a polynomial of degree at most two in the sizes with zero constant, and is bounded on all macroscopic rays with $4\mid m-n$; hence it vanishes. Both sides are real analytic in $\alpha$ through $[0,1]$, by uniform decay in the integral defining $A_\infty$. Thus the normalization and nonzero scaled denominator are valid at one as well.

At $\alpha=1$, the off-diagonal high-mode expansion of $M'$ through offset $2\beta$ is $x^2+x^3$, with all diagonal and endpoint orders unchanged. Cross-label zeros can therefore occur at offsets 2,3 but create no new poles during moves. Initial contours remain admissible, including the mirror interactions in the unreflected gas since the off-diagonal of $M$ has first order two. All scalar and tail arguments above continue to apply. We detail the remaining energy estimates.


Put $z=e^{a/2},\ F=z^4-z^2+1,\ C_0=\cosh a$. Here

$$
M_+=\frac{(z^4-1)F}{z^8+1},\qquad M_-=\frac{F}{z^4-1}.
$$

Thus $M_+>\tanh(a/2)$, $M_-<\coth(a/2)$, with the same strict margins as in the initial-contour test of sa7 §6.2.2. More explicitly

$$
\sinh(a)(1-D\tanh(a/2))/2
 =
 \begin{cases}
 3(z^2-1)/(4(z^2+1))&D=M_-,\\
 (z^4-1)/(4F)&D=1/M_-,\\
 (z^4-1)(3z^4-4z^2+3)/(4(z^8+1))&D=M_+,\\
 (z^2-1)(z^4+1)/(4(z^2+1)F)&D=1/M_+.
 \end{cases}
$$

The perturbations of the initial streams are as in sa7.

For the final odd block use at $\beta=3/2$ the matrix on offsets $1,3/2$ with entries
$(\Xi_\pm(|t-u|)-\Xi_\pm(t+u))/2$, where

$$
\Xi_\pm(t)=\cosh(at)/M_\pm-\sinh(at)-\sinh(a(t-1)_+)
       \mp \sinh(a(t-2)_+)+(1\mp1)\sinh(a(t-3)_+).
$$


By substitution its first diagonals for $+,-$ respectively are
$(1,3)(z^4-1)/(4F)$, and its determinants are
$(1,6)(z^2-1)^2/(8F)$.
Thus the strict bounds hold at the base offsets, and bounded frequencies are stable under fixed small $\kappa>0$. At large $a$, the off-diagonal entries in the offset basis are exponentially small, and the two diagonals are

$$
\tfrac12\mp\tfrac14+o(1),\qquad
  \tfrac12+\tfrac14(1\mp1)e^{-2a\kappa}+o(1),
$$

uniformly for small $\kappa$. The same-label even Schur block is unchanged.

For the removed cross-label Schur term use now

$$
E_1(a;t,u)=\frac{(2C_0-1)C_0 P_tP_u}{\sinh4a}
       -\tfrac12\big[\sinh(a(t+u-2)_+)+\sinh(a(t+u-3)_+)\big].
$$

Since $P_t=2\cosh(a/2)\sinh(a(t-1/2))$, the numerator of the first term is

$$
\sinh(a(t-1/2))\sinh(a(u-1/2))
       \sum_{j=0}^3 \cosh(ja).
$$

Use the same inverse transform as in sa7, folding arguments greater than 4 back by $w\mapsto8-w$, giving exactly the two subtractions. This follows by expanding the product to the four cosines at $t+u-1\pm j,\ t-u\pm j$ with signs $+,+,-,-$ and factor $1/4$.


Consequently the inverse of $E_1/p$, up to a positive factor, is
$\log(F_y(D_0)/F_y(C_1))$, where

$$
y=\cosh(2s),\quad C_1=\cos(\pi(t+u-1)/4),\quad D_0=\cos(\pi(t-u)/4),\qquad
 F_y(c)=\frac{y+c}{y-c}\big[T_8(y)-T_8(c)\big].
$$

Here $T_8$ is the Chebyshev polynomial. Indeed the product of the eight factors $y+\cos(\eta\pm j\pi/4)$ for $0\le j\le3$ differs from the ordinary Chebyshev product by replacing $y-\cos\eta$ by $y+\cos\eta$. At $y=1,c=1$ use the limit.

We have $D_0>C_1$ on the three allowed distances $1,3/2,\beta$. Unless $t=u=\beta$, the two $T_8$ values at the cosine arguments agree since $2t$ or $2u$ is integral. Thus the log is nonnegative. At $t=u=\beta$, $D_0=1,\ C_1=-\sin(\pi\kappa/2)<0$. Then

$$
F_y(1)=T_8(y)-1+2(T_8(y)-1)/(y-1)\ \ge T_8(y)-1+128,
 \qquad F_y(C_1)\le T_8(y)+1.
$$

We used $T_8(y)-1\ge64(y-1)$ for $y\ge1$. This proves the remaining sign. Hence the full convergence including the displaced moment holds at $\delta=\lambda$ as claimed.
