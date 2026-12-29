# Arbitrarily many prescribed nested cylinder arches

This extends single-arch.md. Assume the same algebraic inputs and the contour bounds of reflection.md. We first use finite interpolation alone. The real homogeneous cylinder interpretation uses the positive transfer construction around sa7 §2.

## The finite identity

Use the paired blocks $X,Y$ of sizes $m,n$ and centers $0,\delta$, with $N=m+n$. Between them put lists $U=(u_1,\dots,u_k)$ and $V=(v_1,\dots,v_k)$ of unpaired slots, so the cyclic order is $X,U,Y,V$. Write $D_{UV}$ for the centered Pfaffian on all $2N+2k$ slots. Set

$$
H_{UV}=q^{-k}\langle P_0(X),+^{\otimes k},P_0(Y),-^{\otimes k}
                              \mid\Psi(X,U,Y,V)\rangle.
$$

At homogeneous parameters this is the mass of $k$ disjoint nested arch connections between the two strings of $k$ prescribed ports, including all permitted windings. Indeed same-sign connections are zero, so every surviving disk diagram pairs the two groups across in reverse order. The same argument after contracting the folded caps gives the equivalent sign-reversed expression with $q^k$.

Define

$$
Q(U)=\prod_{i<j}p_2(u_j-u_i)p_3(u_j-u_i)
$$

and similarly for $V$. Then, in the notation of single-arch.md,

$$
\boxed{
 \frac{D_{UV}H_{UV}}{Q(U)Q(V)}
   =\mu^k\sum_{\mathbf h}\Phi(\mathbf h)
      \prod_{l=1}^k\prod_{i=1}^{N}
        R_{\varepsilon_i}(h_i;r_i,u_l-p_i)
        R_{-\varepsilon_i}(h_i;r_i,v_l-p_i).
 }                                                        \tag{1}
$$


After dividing by these $Q$'s the left side is symmetric within $U$ and within $V$. For adjacent transposition this follows from the same-sign braid eigenvalue
$p_2(-w)p_3(-w)/(p_2(w)p_3(w))$ for gap $w=u_{j+1}-u_j$. The apparent poles at gaps $2\lambda,3\lambda\bmod\pi$ are removable by the transposition, and similarly for nonadjacent pairs by permutation. The degree bound of sa7 (5.4) therefore gives Laurent powers between $-N,N$ separately in each $e^{2iu_l},e^{2iv_l}$: before the division the range is $\pm(N+k-1)$ since that slot is occupied. These are also the bounds on the right, where permutation symmetry is immediate.

Induct on $N+k$, including $k=0$ by centers.md. The cap insertion tests of single-arch.md hold separately on each $u_l,v_l$. For example take $u_1=b-r$ with $r$ the last paired angle of X. Pass to the smaller expression with this pair removed and $u_1'=r$. The same calculations as for a single site apply. Each extra member $v_j$ contributes $P(v_j+r)$ on both sides, $P(t)=p_5(t)p_6(t)$. For $j>1$ the extra member $u_j$ in the gas has factor $p_2(u_j-r)p_3(u_j-r)$, which becomes $P(u_j+r)$ after including

$$
\frac{p_2(u_j-u_1)p_3(u_j-u_1)}{p_2(u_j-r)p_3(u_j-r)}
$$

from the $Q$ ratio. Thus all the scalar factors agree. The other cases follow by reversal with negation and by cycling the blocks.


It remains to compare simultaneous leading terms in
$A=e^{2iu_k}, B=e^{2iv_1}$ as both tend to infinity in fixed generic ratio, since the specializations give $2N$ distinct generic roots in each. Use the sign-reversed expression and transport the negative at $u_k$ to the right past Y using qcross.md (2). The error tends to zero by the boundedness of normalized components, exactly as in single-arch.md. The adjacent two-large expansion on $u_k,v_1$ gives

$$
H_{UV}=\frac{\mu}{2\cos(u_k-v_1)}H_{U'V'}+o(1)
$$

where the large slots have been removed from the primed lists. The cup sign from the two removed positions is $q^{-1}$, absorbed in the normalization. The ratio $D_{UV}/D_{U'V'}$ has leading term

$$
(AB)^{N+k-1}2\cos(u_k-v_1)\,
               e^{-4in\delta-2i\sum_{w\in U',V'}w}.
$$

The ratio $Q(U)Q(V)/(Q(U')Q(V'))$ has leading term
$(AB)^{k-1} e^{-2i\sum_{w\in U',V'}w}$
since the sine phases from the ending and starting slots cancel. Thus the leading coefficient after division by $(AB)^N$ is $\mu e^{-4in\delta}$ times the previous-size left side. This is exactly the right-side rule, proving (1).


## Reflection at homogeneity

Now set all centers and all unpaired angles to zero. At an active label $h=\pm1$, put $v=h r-\lambda/2$ in the residue convention of reflection.md. Then

$$
\frac{R_-(h;r,0)R_+(h;r,0)}{R_-(0;r,0)R_+(0;r,0)}
      = \frac{p_6(h r)^2}{p_3(h r)^2}
      = J_{5/2}(v)^2,\quad
  J_t(v)=\frac{\sin(t\lambda+v)}{\sin(t\lambda-v)} .
$$

Thus (1), with all paired angles also set to zero, gives

$$
H_{UV}=\frac{\mu^k [2(2+d)]^{k(k-1)/2}(2+d)^{2Nk} L_{mn}}
                   {p_{2N+2k}(1^{2N+2k})} Z^{(k)}_{mn}.
$$

Here $L_{mn}$ is the old vacant factor, and $Z^{(k)}$ is exactly the unmarked gas of reflection.md with the additional one-letter multiplier $J_{5/2}^{2k}$ in both groups. We claim the limit

$$
\lim_{N\to\infty} N^{k(3k+2)/4}\,H_{UV}                        \tag{2}
$$

exists for fixed $k$, for each interior limit of $m/N$, with $4\mid m-n$. The limit is a real analytic nonnegative function of that fraction. This does not yet assert strict positivity for general $k$.


Modify the old periodization by multiplying $F_R$ by $J_{5/2}^{2k}$, and $F_E$ by its inverse. The winding cancels, preserving the same momentum sum. In the trigonometric limit the endpoint modification is invisible. In oscillator coefficients put

$$
f(a)=\sinh(3a/2)/\sinh4a,\qquad
 j_R\mapsto j_R+2kf,\quad j_E\mapsto j_E-2kf.
$$

There are no new pole or endpoint orders in any used contours since $5/2>\beta$. The original quadratic energy, all charges and all powered $G$ sources are unchanged. The scalar $A_T$ remains unchanged, and $B_T$ is still regular in $q_T$, as $g f=\sinh(a)\tanh(3a/2)/\sinh(4a)$ has at most simple poles on the same lattice. Its new constant term is

$$
B_\infty=4k\int_0^\infty\frac{\sinh a\,\tanh(3a/2)}{a\sinh(4a)}\,da
          =2k\log(4(2+d)/9).
$$

For the last identity use the sine-product evaluation as in reflection.md §5, now multiplying the numerator by $1-e^{-24a}$.


In fact with $s_j=\sin(\pi j/24)$ the sine product for minus twice the integral is $s_3^2s_8^4s_9^4/(s_5^2s_6^4s_{11}^2)=9/[4(2+d)]$.

For odd modes the new $j_\ell$ at zero is $-(1+3k)/2$, for even modes there is no change. Thus the scalar pole in $\log\mathcal P_T$ is now $-(1+3k)^2T/9$, with the determinant term still $T/4$. The static linear term in the charge bound multiplies by $1+3k$. To retain the same estimate (9) of reflection.md note the sign. For the staircase $H(t)=\sum_{|s_i|\le t}r_i$ the updated integral is

$$
-\frac{\pi}{2c_s\lambda}\int_0^{B/2}
      \big[(1-\epsilon)(k_0*H)^2+\tfrac12(1+3k)H\big]\,dt
$$

using $k_0$ for the smoothing kernel. The extra cost is bounded above by a constant depending on $k$ times $\int H_-$, which is at most $\sum_{\rm good} d_i$ because all negative particles are good. This cost is absorbed by the volume source $-c\sum_{\rm good} e^{\nu d_i}$ and $O_k(L)$. The remainder kernels have the same continuation and decay and no changed endpoint singularities. Therefore the same normal-convergence argument, including bounded complex period variations, applies.


Write $p_k=k(3k+2)/4$. By reflection on the same nome circle, the functions
$N^{-5/48+p_k}e^{-A_T-NB_T}Z^{(k)}_{mn,T}$
are uniformly bounded there and have limits since

$$
\frac34\left(\frac14-\frac{(1+3k)^2}{9}\right)=5/48-p_k.
$$

Extract the constant coefficient. This gives existence of the limit of
$N^{-5/48+p_k} e^{-A_\infty-NB_\infty} Z^{(k)}_{mn}$,
locally analytic in aspect by the same tail argument as in profile.md §2. Finally the exponential factors cancel in (2). Indeed with $b_0=2(2+d)/3$,

$$
L_{mn}e^{A_\infty}=(2/3)^N b_0^{N(2N-1)},\qquad
 (2+d)^{2Nk} e^{NB_\infty}=b_0^{4Nk}.
$$

The remaining prefactor converges to a positive constant by the homogeneous Pfaffian estimate. This proves (2).
