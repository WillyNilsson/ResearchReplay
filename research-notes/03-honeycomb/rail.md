# The crossing polynomial of one extra row in a large angular sector

Working proof conditional on the disk exchange and reflection inputs. The estimate concerns an unmodified half-cylinder, with both complementary boundary intervals of comparable length. It does not assert such an estimate after arbitrary obstacles are inserted.

## 1. Statement

Use the notation of deformation/folded.md and deformation/reflection.md. Put $c=\cos(3\lambda), C=\cos\lambda$, with $\lambda=\pi/8$. Take a homogeneous half-cylinder with $2N$ boundary ports split into consecutive blocks of sizes $2m,2n$, $m+n=N$. Take **all** families $M$ of disjoint arches in the cylinder with both ends in the second block, subject to the intervals of their ends in this block being pairwise disjoint (including the ends). Include all lifts, with the physical weight $\mathrm{wt}(M)=\rho^{\#\text{vertices used}}$. Let

$$
P_{mn}(B)=\sum_M B^{2n-\sum_{(i,j)\in M}(j-i)}
                 [\mu(1-B)]^{|M|}\,\mathrm{wt}(M),
 \qquad \mu=2c,\quad \rho=(2C)^{-1}.
$$

Fix a fraction lower bound $\eta>0$ and angle deficit $\epsilon>0$. For $m,n\ge\eta N,\ 4\mid m-n$, the estimate is

$$
|P_{mn}(1-s)|\ \le C_{\eta,\epsilon}
          (N^{3/4}|s|)^{-5/3},\qquad
 |\arg s|\le3\lambda-\epsilon,\quad |s|\le s_0,\quad N^{3/4}|s|\ge z_0.       \tag{1}
$$

Here $s_0>0$ is sufficiently small and $z_0$ sufficiently large depending on the two fixed parameters.

## 2. Finite calculation

Use an angle $\xi=3\lambda/2+iW$ and set

$$
B=\frac{\cosh(2W)-c}{\cosh(2W)+C},\qquad
 J_a(v)=\frac{\sin(a\lambda+v)}{\sin(a\lambda-v)} .
$$

Then with the letters of reflection.md §1,

$$
P_{mn}(B)= B^{2n} Z_{mn}^{W}/Z_{mn},                       \tag{2}
$$

where the numerator changes each letter of label B by the factor
$J_1(v+iW)J_1(v-iW)$.

In fact use the prescribed arch formula of deformation/single-arch.md with block centers zero and $u=\xi-3\lambda,\ v=\xi$. First put $u,v$ adjacent between X and Y. In this sign convention these two rapidities create $00+\omega$ independently of the rest. Move the second one rightward through Y by the disk exchange of sa7 §5.2. At homogeneous base labels the exchanges are $\check R(\xi)$. Read their output sites in Y as vacant and keep the chord between the extra sites. Its spin factor cancels the prefactor in the definition of $H_{uv}$. The strand can go straight across one step of the extra row (changing positions in the braid notation), with weight $C(\xi)=B$ of sa7 §2.2, or take an arch from site $i$ to $j$ in the underlying cylinder. The latter uses $B(\xi)A(\xi)=\mu B(1-B)$ in that table, with all intermediate row positions empty. These alternatives exhaust the surviving diagrams. Indeed a nested arch with no interlacing gives a closed component, because the block strictly below the enclosing outermost arch is nonempty and paired internally by each matching. Equivalently, gluing a noncrossing matching to the row arcs joining occupied indices $2,3$, $4,5$, etc., can give a single component only when indices $1,2$, $3,4$, etc. are paired underneath. The argument uses the disk matching, so counts both possible ways of winding. This gives $H_{uv}=P_{mn}$.

For the scalar cancellation first keep the paired angles $r$ distinct. The quotient $D_{uv}/D$ in single-arch.md is
$\mu\prod_{r,\pm}p_5(\xi\pm r)p_6(\xi\pm r)$ by the cup specialization and symmetry. Divide the two $R$-factors of each pair in that note by its four factors here. For X the quotient is one for all three labels. For Y it is $B(\xi-r)B(\xi+r)$, writing here $B(t)=\sin(t)\sin(3\lambda-t)/[\sin(2\lambda+t)\sin(3\lambda+t)]$. For active Y labels $h=\pm1$ multiply further by

$$
J_{\xi/\lambda-1/2}(z)J_{5/2-\xi/\lambda}(z)=J_1(z+iW)J_1(z-iW),\qquad z=hr-\lambda/2.
$$

These substitutions follow from the three rows of $g_c$ there. The residue rule of reflection.md §1 and then coalescence prove (2).


## 3. Periodic formula

Put $\nu=8/3,\ \mathcal T=2\nu^{-1}\log N,\ w=\Re W,\ D=\mathcal T/2-w$.
It suffices to prove the bound $C e^{-10D/3}$ for $w,D$ sufficiently large and
$|\Im W|\le(3/2-\gamma)\lambda$ for any $\gamma>0$. Indeed
$s=(c+C)/(\cosh(2W)+C)$ gives $N^{3/4}|s|\asymp e^{2D}$, and near $s=0$ one takes the branch $2W=\log(2(c+C)/s)+O(s)$.

Begin with real $W,T$, $T$ near $\mathcal T$. Apply reflection.md §§2–4 at $\theta=0$, periodizing the extra factors by full translates and adding the compensation $J_2^{-3}$ on label B at half-period translates. The two extra logarithms together are odd and their phase at $+i\infty$ cancels the compensating phase there. There is no pole in the initial contour move, as the nearest new offsets are $1$ and $2$ in units of $\lambda$. Write $p=\ell\omega,\ \omega=2\pi/T,\ l=\lambda\omega,\ a=l\ell,\ e=(-1)^\ell$ and $M'=M^{-1}$ as there. In the reflected formula make the replacement

$$
j_\ell{\bf 1}\mapsto {\bf j}_\ell=j_\ell{\bf1}
       +{\bf e}_{B}\left(-\frac{2\sinh(3a)}{\sinh(4a)}\cos(pW)
                          +3e\frac{\sinh(2a)}{\sinh(4a)}\right).
$$

Thus (5) there becomes

$$
Z^W_{mn,T}=\mathcal P_T^W\exp(A_T+F_T)\mathcal J_T^W,\qquad
 F_T=-2\sum_{\ell>0} g(a)\mathbf m^t{\bf j}_\ell/\ell .
$$

The only change to $\mathcal P_T$ replaces $j_\ell^2/M_+$ by
${\bf j}_\ell^t M'{\bf j}_\ell/2$, and the change to $\mathcal J_T$ replaces $j_\ell/M_+$ in the one-particle linear exponent for color $X$ by $(M'{\bf j}_\ell)_X$. These follow by the same Gaussian contractions. All quadratic terms and volume sources are unchanged. The pre-reflection sums on the small circles are holomorphic in $q_T=e^{-T/3}$ on and inside $|q_T|=N^{-1/4}$, with constant term $Z^W_{mn}$. Here the new full translates have convergent tail series since $T$ has real part at least $\mathcal T$ and $w<\mathcal T/2$. The extra compensation uses only half-translates, giving a constant term one for their product.

The extended $F_T$ is likewise holomorphic on this disk and

$$
F_\infty=-2n\log B .
$$

Indeed use the Poisson step in reflection.md §5 on the two additional factors after multiplication by $g$,

$$
\frac{4\sinh(a)\sinh(3a/2)}{\sinh(4a)},\qquad
 \frac{3\sinh(a)}{2\cosh(3a/2)\cosh(2a)}.
$$

Their omitted means at zero after division by $a$ cancel. Their remaining poles are simple on $i\pi\mathbb Z/12$. The shifted full-period terms use translates $jT\pm W$, the alternating terms use $(j+1/2)T$, so the residue powers of $q_T$ converge. The extra constant term is

$$
2n\int_0^\infty \frac{4\sinh a\sinh(3a/2)}{a\sinh(4a)}\cos(Wa/\lambda)\,da=-2n\log B .
$$

For example expand $1/\sinh(4a)$ on the positive half-line and use the sine product at $(4\pm 5/2+i W/\lambda)\pi/8$ and $(4\pm1/2+i W/\lambda)\pi/8$ paired by reflection. The convergence in the claimed open strip follows from decay $e^{-3a/2}$. Consequently it suffices to bound $N^{-5/48}\mathcal P_T^W\mathcal J_T^W$ for $T=\mathcal T+ib,\ |b|\le3\pi$. Indeed on extracting the constant of $e^{-A_T-F_T} Z^W_{mn,T}$ we get $e^{-A_\infty} Z_{mn}P_{mn}(B)$, and $N^{-5/48}e^{-A_\infty} Z_{mn}$ is bounded away from zero by the homogeneous Pfaffian estimate in reflection.md §10.

## 4. Scalar exponent

The common-component amplitude of ${\bf j}_\ell$ to order zero in $a$, treating cosine as an external phase, is

$$
h_\ell=(e-1)/4+3(e-\cos(pW))/4 .
$$

Write $h_\ell^0=(e-1)/4$. Since $M'_+\sim1/(c_s a)$, $c_s=9/8$, and $M'_-\sim2a$, for real parameters

$$
\log\frac{\mathcal P_T^W}{\mathcal P_T}
 =-\sum_{\ell>0}\frac{h_\ell^2-(h_\ell^0)^2}{c_s l\ell^2}+O(1)
 =-\frac{10}{3}(T/2-W)+O(1).
$$

Indeed both $\sum(1-e)(\cos(pW)-e)/\ell^2$ and
$\sum(\cos(pW)-e)^2/\ell^2$ equal $\pi^2(1/2-W/T)$ for $0\le W\le T/2$, by the quadratic Fourier series.

For clarity, the continuation of this estimate does not require the bare Fourier sums at complex parameters to converge. Group the added terms by arguments $0,T/2,W,T/2\pm W,2W$. For each amplitude divided by frequency, remove its double pole at zero. The remainder is regular even at zero and integrable at infinity, since the difference in the original amplitudes decays exponentially and the pole contributes $O(p^{-2})$. Its inverse transform and images give a bounded term by exactly the argument of reflection.md (12), with the omitted zero mean $O(1/T)$. Away from zero the transform continues by the exponentially converging residue series on either half-plane. All arguments other than a fixed zero stay at large longitudinal distance from the period lattice. Thus the remainder continues with the same bound, and the pole terms continue by their quadratic polynomials on the respective intervals. This proves uniformly on the required range, by reflection.md (8),

$$
N^{-5/48}|\mathcal P_T^W|\le C e^{-10D/3}.             \tag{3}
$$


## 5. Field estimate

First move the outer contours at **real** $W,T$ as in reflection.md §6 with $\beta=3/2+\delta$, taking $0<\delta<\gamma/4$ sufficiently small. In each of the charts $+W,-W$ in the longitudinal variable the extra field coefficient for a plus letter is

$$
-M'_{XB}\frac{\sinh(3a)}{\sinh(4a)}
        =-{\bf1}_{X=B}(x+x^2)+O(x^4),\qquad x=e^{-a}.
$$

Thus there are zeros at offsets $\pm1,\pm2$ for B pluses and poles there for B minuses, and no other singularities through absolute offset 3. The half-period compensation starts at offset 2. In particular no new pole occurs during the outer move, and all old endpoint orders through the move are unchanged. The interpretation of the coefficients follows by summing the elementary logarithms as in reflection.md §6. The remainder is regular through the needed offsets by the transform argument of (12) there.

The real low-frequency part of the linear log on noncoincident charts adds to the old one the term

$$
-\frac{\pi}{2c_s\lambda}\frac32
                            \int_w^{\mathcal T/2} H(t)\,dt,             \tag{4}
$$

where $H(t)=\sum_{|s_i|\le t}r_i$ is the neutral scalar staircase of reflection.md §8 on the period $\mathcal T$, and $s_i$ are the longitudinal coordinates. For the calculation take $T=\mathcal T$ first. Indeed $2(h_\ell-h_\ell^0)=3(e-\cos(pW))/2$ multiplies $q_\ell/(c_s l\ell^2)$ in (11) there. Use $q_\ell=p\int H(t)\sin(pt)\,dt$ and $\cos(pW)-e=p\int_W^{T/2}\sin(pt)\,dt$. Uniformly for bounded transverse displacements the difference from (4) is $O(L)$ after separating the local logarithms just listed. To see this use (12) there, now with images based at $W,-W,T/2$. The symmetric pole has the real signed-linear part given by (4), up to constants and quadratic corrections. The quadratic coefficient in the spatial argument cancels since the sum of the extra pole amplitudes is zero, the shifts are symmetric modulo the period, and the charge list is neutral. The images off the charts decay exponentially. In the charts the extracted signed-linear terms are bounded and the local log orders give the remaining possible singularities. The same description by images is valid on continuing the shifts off the real axis.

The extra cost of (4) is at most $C\sum_{\rm good} d_i$, where $d_i=\mathcal T/2-|s_i|$, since negative charges are good. As in deformation/packs.md this is absorbed in the volume source with $O(L)$ error. All pair estimates of reflection.md §8 are unchanged.

### Continuation across the moving pole

By conjugation consider $t=\Im W/\lambda\ge0$. At the final offsets the only possible crossing for $0\le t\le3/2-\gamma$ comes from a central B minus. In the positive longitudinal chart the pole is at $v=iw+(1-t)\lambda$. In the negative chart it is the mirror. Continue past $t=1$ by the usual simple residues, restoring the straight contours. In the positive chart a central compound $\gamma_J$ carrying a bound plus at relative $+1$ has the pole cancelled by its zero at relative source offset 2. Thus only $\gamma_\varnothing,\gamma_{\{-1\}}$ can contribute. At the opposite chart the reflected choices apply. Across both charts at most **one** distinguished residue can occur. Indeed after reflection into a common chart, the alignment order

$$
2-|J|-|J'|+2|J\cap J'|
$$

is strictly positive for the two surviving choices in any combination. The residue therefore cancels the putative next simple pole. For these contour arguments group all meromorphic factors of each compound and use the simultaneous small indentations first. The alignment orders ensure holomorphy on the diagonals. The surviving residue can move by less than $1/2-\gamma$ from the central axis without further crossings. Against central compounds the next possible nonzero offset difference is at least 1. Against an outer letter or pair the separation of the minus from a plus stays above 1, and plus-plus separations stay below $3$ since $\beta+1+1/2-\gamma<3$. The fixed-point charts remain far away. The residual volume source is good, since its effective offset has magnitude at most $1+1/2-\gamma$, and therefore still costs at least $c e^{\nu D}$ in negative log modulus up to a bounded error.

To include such a residue in the quadratic bound, compare with the smeared list in reflection.md §8 using its **unshifted** transverse offset and the same real longitudinal position. The interactions of this one compound with the other $O(L)$ letters or their mirrors cost at most an extra $C L\log(L+2)$. Indeed their signed-linear parts have unchanged real value, and off the alignment charts the difference is bounded per pair by the preceding separation check and exponential image estimates. In each alignment chart the grouped orders are nonnegative, so the displaced log is bounded above locally and the undisplaced smeared log bounded below by $-C\log(L+2)$ after subtraction of their common regular part, using the smearing width $(L+2)^{-4}$. Internal finite parts use the same estimate, and the residue removes the one specified simple pole. No other volume bound is changed.


For complex periods use the common odd bend of reflection.md §9 with arbitrarily small slope, fixed near the ends and zero outside fixed end regions. Choose the lower threshold for $D$ larger than twice the bending width plus a fixed margin. This leaves both moving charts untouched. The extra source remainders away from these charts have bounded continuation by the image estimates. The same argument for the distinguished residue applies, since any nearby longitudinal coordinates are in the straight portion, and the old costs of bending are absorbed in the bin squares.

More explicitly let $\sigma=|1-|\Im W|/\lambda|$ and $u=1+\log^+(1/\sigma)$. On the restored contours the remaining poles cost at most $C L u$ in log modulus. The Jacobians, finite parts, contour choices and all other costs are bounded as in (9) there, giving

$$
C L\log(L+2)+C L u-c\sum n_j^2-c\sum_i d_i
                -c\sum_{\rm good} e^{\nu d_i}.
$$

As in §9 there, reserve the $d_i$ sum for integration and use the remaining negative terms to gain $-cL^2/\log(L+2)$. Summing gives $\log^+|\mathcal J_T^W|\le C u^3$, for instance by keeping $-c'L^{3/2}$. On small fixed indentations at the crossing take a common odd bend of all contours with arbitrarily small slope, supported in fixed neighborhoods of $\pm w$, constant near the two centers, and of transverse displacement less than $\delta\lambda/3$, sending the positive chart a little to the left of the pole. The estimates for the pair kernels with this bend apply as in reflection.md §9 and the signs for the volume terms persist, including the free outer letters. The bound from the moving pole is then uniform in a neighborhood of the crossing. Thus both the local deformation identities and the continued series on either side hold by normal convergence.

Combining this estimate with (3) and coefficient extraction proves
$\log|P_{mn}(B)|\le C-10D/3+C u^3$ away from the exceptional lines. Apply the submean inequality in a fixed small disk in $W$, starting with half the prescribed $\gamma$ and increasing the thresholds for $D,w$ by a constant. The area average of $u^3$ is uniformly bounded because a power of the logarithm is locally integrable in the normal coordinate. This proves (1), including the two exceptional lines.
