# Factorized rapidity coordinates for the open strip

This is a finite identity. The inputs are the strip vacuum theorem and polynomial bound of sa10 §§2–3, the exchange and fusion conventions of that paper, and the basis of sewn.md §§2,3,6,9. The resulting product formula is the open-strip analogue of the individual disk coordinates (6) there.

## 1. Statement

Use $\lambda=\pi/8,\ b=3\lambda,\ c=\cos b,\ \mu=2c,\ q=e^{2i\lambda}$. For the $n$ strip rows of sa10 from bottom to top set $x_j=u_j-b/2,\ a_j^{\rm st}=\cos(2x_j)$. Write $p(X)$ for that paper's $p_n$ in these cosine variables. Write $P(X)$ for its vacuum vector $P_n$, in the spin representation with cup $\omega=q|+-\rangle+q^{-1}|-+\rangle$, not multiplied by the polynomial. Hence $W(X)=p(X)P(X)$. The angles $X$ are the arguments of the upper bras of sewn.md, since (16) of sa10 uses this exchange convention. Use $\mathbf a\in\{-1,0,1\}^n$ for **labels**, with zero sum and $k$ minus signs. Set $S_j(t)=2\sin(j\lambda-t)$ and let $r$ be the symmetric table, rows $-,0,+$,

$$
r(u,v;t)=
 \begin{pmatrix}
 S_2(t)S_3(t)/4&S_3(t)/2&1\\
 S_3(t)/2&\cos t&S_3(-t)/2\\
 1&S_3(-t)/2&S_2(-t)S_3(-t)/4
 \end{pmatrix}_{uv}.
$$

The formula is

$$
\boxed{
 \widehat L_{\mathbf a}(X) W(X)
 =Y_{\mathbf a}(X):=
  2^k\prod_{j:a_j\ne0}\sin(b/2+a_jx_j)
             \prod_{i<j}r(a_i,a_j;x_i+x_j).
 }                                                         \tag{1}
$$

Here $\widehat L=L/D$, with $D=(\mu/q)^k\prod_{i<j}T_{a_i,a_j}(x_j-x_i)$ from sewn.md (6). The lower vacuum uses angles $-X$. All formulas mean rational continuation, so in particular (1) can be used after coalescence where the resulting expression is regular.

A scalar consequence, in the notation $G_{\mathbf a}$ of sewn.md for the unfolded trivalent gas, is

$$
p(X)^2=\sum_{\mathbf a}G_{\mathbf a}(X)\,Y_{\mathbf a}(X)^2. \tag{2}
$$

This follows immediately from (1), spin reversal and constant conjugation, the orthogonality formula sewn.md (3), and $P(X)^\top P(-X)=1$ by planar loop cancellation.

## 2. Sorted noncentral labels

We proceed by induction on $n$. The empty and one-slot cases are trivial. At each size prove all noncentral labels first, leaving a separate argument for the central label. By permutation covariance of the normalized bras, simultaneous exchanges of slots and labels leave each side of (1) unchanged. Sort increasingly, using just the fixed sign tests at both ends and the smaller neutral zero bra in the middle.

For each nonzero label consider the left side before division by $D$. It is Laurent of exponents bounded by $2n-3$ in that slot, with odd powers, by sa10 Lemma 3.2 and occupancy parity. For a minus put the slot first. By reflecting the strip from bottom to top, its occupied component is
$\sin(b/2-x_j)$ times a polynomial in $\cos(2x_j)$ of degree at most $n-2$. For a plus put it last and use the same result with $\sin(b/2+x_j)$ directly. Reflection here takes $u$ to $b-u$ in the reversed row order by the geometric tile symmetries; on the spin embedding, reverse the word and flip signs to preserve cup coefficients. The transfers may first be used at regular physical parameters and then continued.

As for (4) of sewn.md, the prescribed slot has zeros at ordered differences $2\lambda,3\lambda$ against another same sign, and at $3\lambda$ against a zero. The first pair follows from the splitter and cup rules (17) of sa10, neither giving identical occupied signs. The second follows because a cup would require a positive first or negative last spin in the neutral zero bra. Move the relevant slots adjacent by exchanges within classes, which give nonzero scalars generically and do not exchange the tested pair. These are $2(k-1)+(n-2k)=n-2$ sine divisors from $D$. Reflection in the tested slot, after removing its sine, supplies the same divisors at the reflected angle. In particular for two minus signs with the tested one first the second arguments in the divisors become $x_j+x_i$, and for two plus signs with it last they become $-x_j-x_i$. All factors thereby obtained are precisely those in $D Y_{\mathbf a}$ involving that slot, up to constants. Putting a different member of the same class at that end causes no issue since the quotient by $D$ is permutation covariant. The $2n-3$ sine factors use up the Laurent degree. Thus any ratio to the asserted expression is independent of every nonzero-label angle.


Take a minus and plus first, in that order, and impose $x_2=x_1+b$. By (17) the inserted slots carry $C_*=|00\rangle+\omega$; use (12) of sewn.md since their total spin is zero. In diagonal normalization $L^0_{-,+}C_*=q^{-1}$. With primes denoting deletion of this pair, the ratio of the two left sides of (1) at these lengths is therefore

$$
\frac{p(X)}{p(X')}\frac{{\cal A}_{\mathbf a'}(X')}
                     {q\,{\cal A}_{\mathbf a}(X)}.
$$

To evaluate it put $z=x_j-x_1,\ t=x_j+x_1$ for each spectator and $p_i(w)=2\sin(w-i\lambda)$. In the denominator $q{\cal A}_{\mathbf a}/{\cal A}_{\mathbf a'}$ the pair contributes $\mu$, and each spectator contributes

$$
f(-,a_j;z)f(+,a_j;z-b)=p_5(z)p_6(z)
$$

by the three entries of sewn.md §9. By (20) of sa10 the resulting net pair factor is

$$
\frac{\cos(2x_1)+\cos(2x_2)+\rho}{\mu}
   =2\sin(b/2-x_1)\sin(b/2+x_2).
$$

The net spectator factor is

$$
\frac{(\cos(2x_j)-\cos(2x_1-6\lambda))
       (\cos(2x_j)-\cos(2x_1+12\lambda))}{p_5(z)p_6(z)}
  =\sin(3\lambda-t)\sin(2\lambda-t)
  =r(-,a_j;t)r(+,a_j;t+b).
$$

Thus the specialization yields exactly the ratio of the two proposed $Y$'s. Induction at size $n-2$ now proves (1) for noncentral labels.

## 3. Central projection

Write $H(X)=\widehat L_{\mathbf0}(X)W(X)$, $Y=Y_{\mathbf0}$. This is symmetric; inversion $X\mapsto-X$ leaves it unchanged by the row reversal and sign flip used above. Conjugation of constants and reversal of signs send the upper bra at $-X$ to its lower counterpart at $X$. Therefore on the real locus the identity $P(X)^\top P(-X)=1$ and sewn.md (3) give

$$
|H|^2=\frac{p(X)^2}{G_{\mathbf0}}-
           \sum_{\mathbf a\ne\mathbf0}
                \frac{G_{\mathbf a}}{G_{\mathbf0}}Y_{\mathbf a}^2. \tag{3}
$$

In fact the noncentral lower factor is $Y_{-\mathbf a}(-X)=Y_{\mathbf a}(X)$.

All possible poles of $H$ in the torus of the Laurent variables $e^{ix_j}$ occur at real-difference hyperplanes $x_j-x_i\in\lambda\mathbb Z$, as for (6) of sewn.md: $W$ is Laurent, and the basis denominators consist of braid denominators, triangular diagonal entries and divisors from $D$. The right side in (3) has at most simple poles on each such hyperplane. This is immediate from the $g_0$ table: $g_{0,0,0}=p_2p_3p_5p_6/(p_1p_7)$, and every inverse or ratio to this entry has at most simple poles. A pole in $H$ would give at least a double pole along a generic real transverse line, since the real locus of each candidate divisor is Zariski dense. Hence $H$ is Laurent.

Its exponents are bounded by $n-1$ in each slot by the $2n-2$ bound on $W$, the $n-1$ growth of the incident $T_{00}$ product, and boundedness of $L_{\mathbf0}$ at both Laurent extremes as in sewn.md §6. They have parity $n-1$: a shift of $x_j$ by $\pi$ gives the occupied-slot sign both on $W$ by sa10 and on $L_{\mathbf0}$ by the braid transformation and its vacant normalization. For the latter, shifting a crossing angle by $\pi$ conjugates the exchange by the occupied-slot signs on the corresponding incoming and outgoing locations. Thus after the shift the lower noncentral bras transform by that sign up to nonzero scalars, by induction on the shorter zero word; use the annihilator characterization for the upper central one. The remaining shift factor from $D$ is $(-1)^{n-1}$.


At $x_1=b/2$ slot 1 is vacant with the shorter vacuum on the rest by the last part of sa10 §2. By (12) in sewn.md and (19) in sa10,

$$
H(b/2,X')=H(X')\prod_{j>1}
   \frac{\cos(2x_j)+\cos\lambda}{T_{00}(x_j-b/2)}
      =H(X')\prod_{j>1}\cos(x_j+b/2).
$$

In particular this agrees with $Y$ there.

For $n=2$ the exact vacuum is

$$
W=(\cos(2x_1)+\cos(2x_2)+\rho)|00\rangle+
        4c\sin(b/2-x_1)\sin(b/2+x_2)\omega
$$

by the preceding noncentral formula. The two-slot zero bra has coefficient $q\sin(2\lambda)/\sin(\lambda-w)$ on $-+$, for $w=x_2-x_1$, by sewn.md §6. Substitution gives $H=\cos(x_1+x_2)$.

Let $n\ge3$ and specialize $w=x_2-x_1=\lambda$ at generic real angles. In (3) the $p^2/G_{\mathbf0}$ term vanishes. The only surviving pairs in the ratios have labels $00$ or $-+$. For fixed remaining labels their ratios are opposite: the direct pair factors satisfy

$$
\left.\mu^2\frac{g_{0,-,+}(w)}{g_{0,0,0}(w)}\right|_{w=\lambda}
  =\left.\frac{\mu^2p_7}{p_0p_2p_3}\right|_{w=\lambda}=-1
$$

and, writing $z=x_j-x_1$,

$$
g_{0,-,v}(z)g_{0,+,v}(z-\lambda)
       =g_{0,0,v}(z)g_{0,0,v}(z-\lambda)
$$

for each spectator label $v$. The two proposed products $Y_{\mathbf a}$ are identical there since

$$
2\sin(b/2-x_1)\sin(b/2+x_1+\lambda)=\cos(2x_1+\lambda),
 \qquad
 r(-,v;t)r(+,v;t+\lambda)=r(0,v;t)r(0,v;t+\lambda).
$$

Thus all terms cancel except the noncentral companion of the zero label, giving $|H|^2=Y^2$ at this specialization.

The ratio $H/Y$ on this hyperplane is a Laurent unit. Indeed $Y$ here is a product of cosines of sums of two variables plus real shifts, or of $2x_1+\lambda$; after Laurent factorization each divisor has a dense real locus. The modulus equality therefore excludes poles, and multiplication by the reflected conjugate gives one. Such a unit is a phase times a monomial. The degree bound on $H$ and the attained extreme exponents of $Y$, namely $\pm(2n-2)$ in $e^{ix_1}$ and $\pm(n-1)$ in each spectator, force the monomial powers to be zero. Taking the third slot to $b/2$ proves the phase one by the preceding vacancy identity, with $Y$ generically nonzero there. Symmetry now gives $H=Y$ whenever the last angle differs by $\pm\lambda$ from some other angle. After multiplication by $e^{i(n-1)x_n}$, the difference is a polynomial of degree at most $n-1$ in $e^{2ix_n}$, with $2(n-1)$ distinct generic roots. This proves (1), and hence (2).


## 4. Every bridge displacement

Let $B(X)$ denote the one-strand weight in the inhomogeneous strip, from the bottom port immediately left of a cut between columns to the top port immediately right of it. At physical $u_j=\lambda,2\lambda$ each row is one honeycomb band. The two other admissible values $0,b$ are flat rows with deterministic drift. More explicitly write

$$
h=\#\{j:u_j=\lambda,2\lambda\},\qquad
  t=1+\sum_j \cos(8u_j/3).
$$

Then $B$ is the ordinary individual bridge mass in the honeycomb strip of height $\sqrt3 h/2$, horizontal port displacement $t$, when $h>0$. This follows by the same flattening of the mixed rows as in sa10 Lemma 2.3. The lower marked port precedes the cut by $1/2$, the upper exceeds it by $1/2$. The cut itself has horizontal displacement $\sum_j\cos(8u_j/3)$. Flat-row nontrivial strands require precisely the deterministic staggered routing of occupied edges, with unit weights. In particular every $t\in h/2+\mathbb Z$ is possible.

Extend $G_{\mathbf a}$ as given by its product to any charge and use

$$
Y^*_{\mathbf a}(X)=2^{\|\mathbf a\|_1/2}
 \prod_{j:a_j\ne0}\sin(b/2+a_jx_j)\prod_{i<j}r(a_i,a_j;x_i+x_j).
$$

Define

$$
d_-(x)=2\sin(\lambda/2-x)\sin(b/2-x),\quad
 d_0(x)=\frac{\sin(b/2-x)}{\cos(x+\lambda/2)},\quad
 d_+(x)=\frac{1}{\cos\lambda+\cos(2x)}.
$$

Then

$$
\boxed{
 p(X)^2B(X)=\mu^{-1}
    \sum_{\sigma(\mathbf a)=1}G_{\mathbf a}(X)Y^*_{\mathbf a}(X)^2
                  \prod_{i=1}^n d_{a_i}(x_i)^2.
 }                                                         \tag{4}
$$


Indeed put a new bottom row $u=0$ in the left half, a new top row $u=b$ in the reflected right half. Use the minus spin on the first new left port and on the last new right port. The last part of sa10 §2 and its reversal identify the marked components exactly as the one-source states just specified. Their open strands have coefficients $q^{-1},q$ and matching sign $+$ at the cut. In the contraction the remaining cup factors cancel along the strand, while closed loops vanish. Thus

$$
B(X)=[(\langle-|\otimes I)P(-b/2,X)]^\top
             [(I\otimes\langle-|)P(-X,b/2)].
$$

Insert the charge-one resolution as in sewn.md §8. The upper test is $L_{(-,\mathbf a)}$, the lower $R_{(\mathbf a,-)}$ at the appropriate negative list. Their two $Y$-products are the same:

$$
Y_{(-,\mathbf a)}(-b/2,X)
      =\sqrt2\sin b\,Y^*_{\mathbf a}(X)
            \prod_i r(-,a_i;x_i-b/2).
$$

The product of the $D$-factors divided by the cut diagonal overlap is
$\mu G_{\mathbf a}(X)\prod_i T_{-,a_i}(x_i+b/2)^2$.
By sa10 (19) each strip polynomial gains
$\prod_i(\cos\lambda+\cos(2x_i))$.
Use $2\mu\sin^2b=\mu^{-1}$ and

$$
\frac{T_{-,e}(x+b/2)r(-,e;x-b/2)}
      {\cos\lambda+\cos(2x)}=d_e(x)
$$

to obtain (4).

For comparison with the contour representations note the identity

$$
G_{\mathbf a}(X)Y^*_{\mathbf a}(X)^2
  =2^{-n(n-1)-\sigma(\mathbf a)^2}
       \prod_{i:a_i\ne0}4\mu\sin^2(b/2+a_i x_i)
       \prod_{i<j}g_{0,a_i,a_j}(x_j-x_i)
                   g_{1,-a_i,a_j}(x_i+x_j),                         \tag{5}
$$

by $r(u,v;t)^2=2^{-2(1+uv)}g_{1,-u,v}(t)$. Thus the mirror has opposite charge and **different** pair table in the open geometry.


## 5. A contour form for the two sectors

The remaining sections give a route to asymptotics. We include the unreflected contraction and boundary rotation. The estimates for using the reflected stream at growing period are separate.

Write $Q=0,1$ for the total charge; this letter does not denote $e^{i\lambda}$ in these sections. Let

$$
\Lambda(X)=\prod_{i<j}g_{0,0,0}(x_j-x_i)r(0,0;x_i+x_j)^2.
$$

Let $K_0,K_1,c_\star$ denote the two kernels and $4\cos\lambda$ of sa7 §5.4. Use

$$
U(v)=\frac{\sin(v-\lambda/2)\sin(v+3\lambda/2)}
            {\sin(v+\lambda/2)\sin(v-3\lambda/2)},\qquad
 V(v)=\frac{\cos^2(v-\lambda/2)}{\cos^2(v+\lambda/2)}.
$$

Define

$$
F_X(v)=\prod_j U(v-x_j)V(v+x_j),\qquad
 F_0(v)=\frac{\sin(2\lambda+v)\cos(2v+\lambda)}
                 {\sin(2\lambda-v)\cos(2v-\lambda)},\qquad
 D_*(v)=\frac1{(2\sin(\lambda-v)\cos v)^2}.
$$

Initially take sufficiently small complex $x_j$. Write $Z_Q(X)$ for the sum over lists of charges $r_i=\pm1$, $\sum r_i=Q$, with one factorial denominator for each sign. Integrate with $dv_i/(2\pi i)$ counterclockwise on small circles around $-r_i\lambda/2$, using the one-letter and pair factors

$$
r_i c_\star K_1(2v_i)^{-1/2}
      [F_X(v_i) F_0(v_i) D_*(v_i)^Q]^{r_i},\qquad
 \left[\frac{K_0(v_i-v_j)}{K_1(v_i+v_j)}\right]^{r_i r_j}.          \tag{6}
$$

The inverse square root is $2\cos(2v+\lambda)\cos(2v-\lambda)/\cos(2v)$. Then

$$
p(X)^2=\Lambda(X) Z_0(X),\qquad
  B(X)=\frac{1}{2\mu}\prod_i d_0(x_i)^2\ \frac{Z_1(X)}{Z_0(X)}.      \tag{7}
$$


In fact the pair identities of sa7 §5.4 applied to (5) assign to each nonzero $a_j=r$ a letter $v=x_j-r\lambda/2$. The unmirrored interactions give the $U,K_0$ factors and a $\mu$ per active slot from the residue. The mirrored interactions against the opposite charge give the $V,K_1$ factors, with a needed correction for the missing mirror self-pair. This correction, including the remaining one-body term of (5), is precisely

$$
\frac{4\sin^2(b/2+r x_j)}{V(v+x_j)^r}
    =K_1(2v)^{-1/2}F_0(v)^r.
$$

Moreover $d_r(x_j)^2/d_0(x_j)^2=D_*(v)^r$. Repeated choices of the same slot give a zero through $K_0(0)$ or $1/K_0(\pm\lambda)$. This proves (7) for generic sufficiently small $X$ and then by continuation, retaining the relative constant $2^{-1}$ for charge one in (5).


## 6. Periodization

Put $v=iy,\ \omega=2\pi/T,\ z=e^{\omega v}$. Define the periodized logs $\mathcal K_{i,T}$ of $K_i$ as in sa7 §6.1 by periodizing the decaying part and leaving the linear part unaltered. Use $c_{\star,T}$ from the half finite part of the diagonal as there. Use the same convention for $S_j^{\rm abs}(y)=\log(4|\sin(iy-j\lambda)|^2)$, $j=1,4$, with linear term $2|y|$. For the one-body sources, $F_X$ has unit tails, so take the product of its translates by $iT\mathbb Z$. Use

$$
\log D_*(iy)=\log4-S_1^{\rm abs}(y)-S_4^{\rm abs}(y)
                      +\log\frac{\sin(\lambda+iy)}{\sin(\lambda-iy)}.
$$

For $F_0$ and this last sine ratio take the symmetric sum of log translates, using the odd branch at zero. Also insert the half-period translates of $(1-Q)\log F_E$, where
$F_E(v)=\sin(b-v)/\sin(b+v)$, paired at opposite half-integer translates. The resulting total winding of the odd logs is $Q$: the limits at $i\infty$ of the three base logs before their multipliers are $2i\lambda,6i\lambda,-2i\lambda$, respectively. Denote the resulting integral by $Z_{Q,T}$. The collision zeros of (6) are preserved by periodization, so on its original circles the sum is still finite. It is holomorphic near $e^{-T}=0$ with constant term $Z_Q$, by the analytic tails.

Use $M$ of sa7 §6.1 with entries $M_{AA}=M_{BB}=M_0,\ M_{AB}=M_{BA}=M_1$. On mode $\ell>0$ put $p=\ell\omega,\ a=\lambda p$, and define

$$
\begin{split}
 g&=\sinh(a)/\cosh(3a/2),\quad
 j_0=\sinh(2a)/\sinh(4a)-\sinh(a/2)/\sinh(2a),\\
 j_D&=\sinh(3a)/\sinh(4a),\qquad
 k_D=(\cosh(3a)+1)/\sinh(4a),\qquad
 j_E=\sinh(a)/\sinh(4a),\\
 \eta_\ell&=-Mg\sum_j (e^{p x_j},e^{-p x_j})^t
       +(j_0+Qj_D-(-1)^\ell(1-Q)j_E)\mathbf 1
       +Q k_D(-1,1)^t.
\end{split}
$$

The mode contribution of the linear sources for a charge $r$ is
$r(\eta_{\ell,B}z^\ell-\eta_{\ell,A}z^{-\ell})/\ell$.
Indeed the odd sine-ratio transform of ../deformation/reflection.md §2 applies to $F_0$, since the second ratio there is
$\sin(3\lambda-2v)/\sin(3\lambda+2v)$.
The same formulas apply to the $U,V$ sources with shifts $v\mp x_j$, giving the exponential factors. Their opposite windings $-1/4,1/4$ also contribute the constant $r\omega\sum_j x_j/2$. The odd unshifted and endpoint logs additionally give $rQ\log z$.


The even logarithms $S_j^{\rm abs}$ have the periodized expansion

$$
2(y^2/T+T/6)+I_j/T-2\sum_{\ell>0}
         \frac{\cosh((4-j)a)}{\sinh(4a)}\frac{\cos(\ell\omega y)}{\ell},
$$

giving the $k_D$ term. Here

$$
I_j=\int_{\mathbb R}(S_j^{\rm abs}(y)-2|y|)\,dy
      =\lambda^2(-64/3+16j-2j^2)
$$

by the cosine series of the log, for $0\le j\le4$. The pair logs $\mathcal K_{0,T},\mathcal K_{1,T}$ likewise have polynomial parts
$\pm2(y^2/T+T/6)$, regular means
$(I_0+I_2-I_1)/T,\ (I_4-2I_3)/T$, respectively, and coefficients $-2 M_i/\ell$ on the cosines. Combining all pair and half-self logs gives the polynomial part

$$
\frac4T Q\sum_j r_j y_j^2+\frac{T}{3}Q^2.
$$

Thus all position quadratics cancel those of the $D_*$ source. The regular means contribute
$Q^2[(I_0+I_2-I_1-I_4+2I_3)/2-I_1-I_4]/T=-17Q^2\lambda^2/(3T)$.
The net common constant factor is

$$
\exp\big[(\log4-T/3-17\lambda^2/(3T))Q^2+Q\omega\sum_j x_j/2\big]. \tag{8}
$$

All statements apply to the real $y$ formulas and then by meromorphic continuation to the desired contours, with the finite-part prescription on the diagonal.

## 7. Unreflected oscillator contraction and rotation

Use two labels $A,B$, integer momenta, and the currents $E_R(v)=\omega X_{X,r}(z)$, $R=r e_X$ as in ../deformation/reflection.md §3. Write $S$ for the matrix interchanging the two labels, and use at each mode

$$
R_\ell=S(M-I)(M+I)^{-1},\qquad
 \xi_\ell=\sqrt{2/\ell}\,(I+M)^{-1}\eta_\ell.
$$

Use the boundaries

$$
|B_S\rangle=\exp\left[\sum_{\ell>0} a_{A,\ell}^*a_{B,\ell}^*\right]
     \sum_{h\in\mathbb Z}(-1)^h|h,h\rangle,\qquad
 \langle U|=(-1)^Q\langle 0,-Q|
 \exp\left[\sum_{\ell>0}(\tfrac12 a_\ell^t R_\ell a_\ell+
                    \xi_\ell^t a_\ell)\right].
$$

Divide matrix elements by the **oscillator** vacuum contraction with no fields (omit the momentum factor entirely in this denominator). Use only label A for the old field list. The chosen momenta impose $\sum r_i=Q$ and select the right momentum $h=-Q$. After multiplying by (8) the normalized contraction of the current list, ordered smaller radii on the left, is the old integrand with its charge signs.

Here are checks on the calculation. The Gaussian formula of ../deformation/reflection.md §3 applies with the right squeeze $\epsilon I$ replaced by $S$, commuting with $R_\ell$; the resolvent $D=(I-SR_\ell)^{-1}=(I+M)/2$. The source is then exactly the series with $\eta_\ell$ in §6. Put $t_i=\omega y_i$. Including normal ordering, the pair exponent for $i<j$ is $r_i r_j/\ell$ times

$$
2M_1\cos(\ell(t_i+t_j))
     -2M_0\cos(\ell(t_i-t_j))-2i\sin(\ell(t_i-t_j)).
$$

The two real terms are the required nonzero modes. On the diagonal self the contribution is
$[M_1\cos(2\ell t_i)-M_0+1]/\ell$ besides $\log\omega$, precisely the finite part. The phase from the sine sum is
$-\exp(i r_i r_j(t_i-t_j))$ per pair. Its linear powers combine with the momentum powers $z_i^{-2r_i(-Q+\sum_{j>i}r_j)-1}$ to give $\prod_i z_i^{Qr_i}$. For $L$ letters the remaining sign $(-1)^{L(L-1)/2}$ equals $\prod_i r_i$ since $Q=0,1$. This verifies the contraction.


At the right boundary the exact field identity

$$
(X_{A,+}(z)+X_{B,-}(z^{-1}))|B_S\rangle=0
$$

holds, and so does its sign reversal. Indeed at output momentum $(h+1,h)$ both terms have the same momentum power $z^{-2h-1}$, opposite signs, and the same creation exponent by translating the off-diagonal squeeze. Unlike the same-label reflection there is no coincident self series; this is a coefficientwise statement on the energy shells.

Deform old small circles to the two near-central upward axes at $\mp\epsilon\lambda$ and two outer axes at $\mp b_0\lambda$, where $b_0>1/2$ is sufficiently close to $1/2$, for small $X$. The integration signs in order are minus, plus, minus, plus. There are no additional pair poles in this move: opposite signs always stay separated, their largest separation is below $2\lambda$, and equal signs have separation below $\lambda$. The mirror factors have no poles in this range. The endpoint chart adds no singularities there. With zero modes $e_X,f_X$ for the plus and minus fields, the ordered central action is $e^{e_A} e^{-f_A}$. The outer right minus fields convert to minus copies of the outer left plus fields of label B by the boundary identity, in reverse order. These commute with the A fields. For the central action use

$$
e^{e_A}e^{-f_A}|B_S\rangle
   =W_A(1)e^{-e_A}|B_S\rangle
   =e^{f_B}W_A(1)|B_S\rangle,
\quad
 W_A(1)|B_S\rangle=
   \exp\left[-\sum_{\ell>0}a_{A,\ell}^*a_{B,\ell}^*\right]
                   \sum_{h\in\mathbb Z}|-h,h\rangle,                 \tag{9}
$$

by the integral Weyl sign of sa7 §6.1.2. Thus the new streams consist of outer plus fields of A and B each with coefficient $-1$, and central minus fields of B with coefficient $+1$, in the sense of ordered products with factorial denominators. Their total charge is $-Q$. The left boundary is unchanged; the new right squeeze is $-S$, yielding $M^{-1}$. Equation (9) is exact algebraically on each energy shell. For the full integrated identity one must also justify convergence of the expansions on the displaced streams, as in the other reflected contour problems.
