# Cross-fusion with displaced pair centers

Use the conventions of qcross.md and ../deformation/folded.md, with $d=\sqrt2,\ b=3\lambda,\ q=e^{2i\lambda},\ u=e^{ib},\ \mu=2\cos b$. Here a pair of angle $y$ has labels $p+y,p-y$, where $p=0$ for the X list and $p=\delta$ for Y. Bras $K_0(y), K_\pm(y)$ depend only on $y$, as before. Put $E=e^{i\delta}$. Use $D_N$ for the centered Pfaffian $p_{2N}$ and $S=S(X|Y)$ for the normalized spin observable with these labels. With $Z_i=e^{2iv_i}$ for the actual unpaired labels, put

$$
J=Z^\top H(Z)^{-1}\mathbf1,\qquad
 H(Z)_{ij}=\frac{Z_j^2-Z_i^2}{Z_j^2+d Z_i Z_j+Z_i^2}.
$$

All statements apply at generic values including complex displacements. In taking real projections we use $\delta$ purely imaginary, nonzero near zero, and real generic pair angles for the spectator lists. This makes $J,D_N,S$ real. Indeed $\overline Z$ permutes $Z$ within each pair, the centered polynomial has the same unambiguous half-power normalization, and for $S$ conjugation followed by reversing, negating and cycling the lists returns the original normalized disk contraction. This last assertion uses exactly the disk interpretation and sign convention in qcross.md. Evenness in each paired angle and within-list symmetry with one fixed center are unchanged.

## 1. Two large single sites

Keep the lists $X,Y$ fixed, and insert adjacent single sites $r,t$ in the gap between the two lists. Write

$$
a=e^{-2ir},\qquad h=e^{-2it},\qquad
 D(a,h)=a^2+d ah+h^2,\quad U=\sum_i Z_i .
$$

We take $a,h\to0$ on their indicated sheets. Use **small-variable** uncentered Pfaffian coordinates $Z_i^{-1},a,h$, appropriate to the reversed rapidity convention in qcross.md. After dividing by $p_{2N}(Z^{-1})\prod Z_i^{-2}$, its denominator is

$$
P(a,h)=(a+h)[1+(1+d)(a+h)U]-dD(a,h)J+O((|a|+|h|)^3).          \tag{1}
$$

To see this take the two small rows first. The skew block for old sites is $-H(Z)$. The small-to-old block rows $R_a,R_h$ have $R_a=\mathbf1^\top-da Z^\top+O(a^2)$, and similarly for $h$. Schur complementation adds $-R_a H(Z)^{-1}R_h^\top=d(a-h)J+O((|a|+|h|)^2)$ to the top-right small skew entry. Multiply by $D(a,h)/(h-a)$ and the old-site prefactors. The Schur correction is antisymmetric so the division in the error is harmless. This proves (1).

Let $T(r,t)$ be the single-arc mass between $r,t$ with all old pairs contracted by $P_0$. Explicitly it is the earlier plus, later minus contraction divided by $q$. In the unmarked old pairs only vacancies and caps occur, and any loop is killed. Thus

$$
T(r,t)=\frac{\mu\sqrt{ah}}{a+h}
  \left(1+ \frac{id J(h-q^{-3}a)(h-q^{-2}a)}
                          {(1-q^{-5})(a+h)}
        +O((|a|+|h|)^2)\right) .                                 \tag{2}
$$

Here and below ratio limits stay away from $a+h=0$. Indeed $P T/\sqrt{ah}$ is analytic by sa7 (5.4). At the two slopes $h/a=q^{-3},q^{-2}$ with $t=r+3\lambda,r+2\lambda$, respectively, the ascending cup and splitter give $T=1,\rho$, since the paired old contraction with all remaining slots vacant is one. Equivalently $T=\mu\sqrt{ah}/(a+h)$ on both slopes. This determines the constant and both linear coefficients of $PT/\sqrt{ah}$ from (1). In (2) the needed cancellation in multiplying by $P$ is

$$
\left.\frac{i(h-q^{-3}a)(h-q^{-2}a)}{1-q^{-5}}\right|_{h=-a}
            =D(a,-a).
$$

Since its correction vanishes on the two prescribed slopes, (2) follows.

For later use the same proof at the leading order gives

$$
q^{-1}\langle P_+(X),-0,P_0(Y)\mid\Psi(X,r,t,Y)\rangle
       =\sqrt a\,\frac{(a-q^3 h)L_X}{a+h}+O((|a|+|h|)^{3/2}),       \tag{3}
$$

where $L_X$ is the corresponding coefficient with a single site, as in §2 below. When using $0-$ replace $\sqrt a(a-q^3 h)$ by $\sqrt h(h-q^{-3}a)$. In fact the analytic numerator after removing the square root vanishes at $h=q^{-3}a$ by cup insertion and has first coefficient on the deletion line from the single-site rule. The same holds for $L_Y$, interchanging free signs to put the earlier plus first.

More generally, the leading normalized spin vector on two large sites and any fixed spectators is the lower vector with the slots occupied by

$$
|00\rangle+\frac{\mu\sqrt{ah}}{a+h}\omega .
$$

For slots $00$, the numerator has first term $a+h$ times the lower vector by deletion on both lines. For a single occupied slot the argument of (3) applies componentwise, and when both are occupied the constant after removing $\sqrt{ah}$ is fixed on the cup slope. In particular any cap contraction on these two slots has zero leading contribution, by $\omega^\top \omega=0$.


## 2. First-order transport

With one single site $r$ in the X–Y gap set

$$
L_X=\lim_{r\to-i\infty}
 e^{ir}q^{-1}\langle P_+(X),-,P_0(Y)\mid\Psi(X,r,Y)\rangle,\quad
 L_Y=\lim_{r\to-i\infty}
 e^{ir}q^{-1}\langle P_0(X),+,P_-(Y)\mid\Psi(X,r,Y)\rangle .
$$

They exist by deletion and (5.4) of sa7. For imaginary $\delta$ and real pair angles, reflection combined with complex conjugation identifies $\overline{L_X},\overline{L_Y}$ with the same coefficients when the single site is in the other gap. Here the involution $p\mapsto-\bar p$ fixes both centers, and reversing each block just permutes its pairs. The local movement formula (2) of qcross.md still applies at $r-p$, so its linear term has the additional factor $e^{ip}$. Move the single site past Y for $L_X$, or past X in the cyclic list $Y,r,X$ for the other coefficient. Always choose the cyclic cut and free signs so the earlier sign is plus and the transported one minus. The result is

$$
\overline{L_X}-L_X=id E S,\qquad
 L_Y-\overline{L_Y}=id S.                                       \tag{4}
$$


There is also a useful exact scalar identity valid for arbitrary displacement:

$$
L_X+E L_Y=\mu J .                         \tag{5}
$$

Indeed move $t$ around all the old pairs in the cyclic list $r,t,Y,X$, holding $r$ fixed. By the same local movement formula and single-site deletion at $h=0$, the coefficient of $\sqrt h$ in $T(t,r)-T(r,t)$ is $id$ times the sum of the two single-site masses, weighted by $1,E$ on their respective blocks. Divide by $\sqrt a$ and then let $a\to0$ to obtain the left side of (5) times $id$. From (2) the same iterated limit is $id\mu J$, since the difference of the two quadratic products in (2) is $(1-q^{-5})(a^2-h^2)$. The remainders remain valid at $h=0$ after removing $\sqrt h$, directly from the analytic numerator argument. The same proof allows extra single old sites, with unmarked vacancy and first marked term weighted by $e^{iv}$, using the one-slot transport.


## 3. Cross-fusion of a large pair in each block

Take $r\to-i\infty$ on the imaginary axis and $s=b-\delta-r$, and set

$$
R=e^{2ir},\qquad \xi=q^{-3}E^2,\qquad
 t=\delta-s=r+2\delta-b,\quad g=u/E^2,\qquad w=g^2=q^3/E^4.
$$

Thus $e^{-2is}=\xi R$ and for the two outer single sites $r,t$, $a=R^{-1}, h=w a$. Define

$$
\begin{split}
 B&=\frac{1-q^3w-E^{-2}(w-q^{-3})}{1+w},\\
 V&=\frac{E}{u}(R+q^3+E^{-2})
 \left(1+\frac{\mu g}{1+w}\right)
 +\frac{E}{u}\frac{id\mu g J(w-q^{-3})(w-q^{-2})}
 {(1-q^{-5})(1+w)^2}.
 \end{split}
$$

Then

$$
S(X,r\mid s,Y)=V+S(X\mid Y)+B(L_Y-E L_X)+O(R^{-1}).                \tag{6}
$$

In particular for imaginary $\delta$ near zero and real spectator angles the difference from $V$ is bounded and

$$
\lim \Im\!\left[\frac{S(X,r\mid s,Y)-V}{B}\right]
     =\left(\Im(1/B)+(1+E^2)/\sqrt2\right)S(X\mid Y).                \tag{7}
$$

This follows from (4). Here and in using the rule $B\ne0$ holds near $E=1$, where $B=-i\sqrt2$.

To prove (6), the slots $r,-r,\delta+s,\delta-s$ admit cup insertion on the inner two. The four resulting bras on the outer two are

$$
\begin{split}
 C_{00}&=\langle00|+k_r k_s\omega^\top,\\
 C_{10}&=\ell_r(\langle+0|+k_s\langle0+|),\\
 C_{01}&=\ell_s(\langle0-|+k_r\langle-0|),\\
 C_{11}&=\ell_r\ell_s(\langle+-|+q\langle00|).
 \end{split}
$$

The term $C_{00}$ with a mark each in X and Y gives the old $S$ to leading order, by the last observation of §1. The term $C_{11}$ gives $\ell_r\ell_s(1+T(r,t))$. Inserting (2) and

$$
k_r=-u+O(R^{-1}),\quad k_s=-1/u+O(R^{-1}),\quad
 \ell_r\ell_s=\frac E u(R+q^3+E^{-2})+O(R^{-1})
$$

gives $V+O(R^{-1})$. Finally $\ell_r\sqrt a\to1,\ \ell_s\sqrt a\to E/u$. Inserting (3) into the $C_{10}$ and $C_{01}$ terms gives $B L_Y-E B L_X$, as claimed.

The corresponding asymptotic for the enlarged $J_{\rm tot}$ is

$$
J_{\rm tot}= R\frac{D_w}{w(1+w)}
          + \left(1-\frac{d\mu^2 D_w}{(1+w)^2}\right)J+O(R^{-1}),
 \qquad D_w=1+d w+w^2.                                          \tag{8}
$$

The inner pair at ratio $q^3$ deletes exactly because of its two singular skew entries. For the remaining $r,t$ take the **large** variable form of $H$ and eliminate the old block. The two large-to-old rows are $R_a=-\mathbf1^\top+d a Z^\top+O(a^2)$, and $R_h$ similarly. Hence the Schur-complement top-right entry is $(1-w^2)/D_w+d(h-a)J+O(a^2)$; the reduced two right sides are $1-daJ+O(a^2),1-dhJ+O(a^2)$, and the reduced left sides $1/a-J+O(a^2),1/h-J+O(a^2)$. The resulting two-by-two skew inverse pairing plus the old $J$ gives (8). This calculation may first be used at generic $\delta$.


## 4. Scalar recurrences and uniqueness

The unpaired inverse pairing $J$ is invariant under ordinary deletion at ratio $q^3$ and ordinary merging at $q y,q^{-1}y\mapsto y$. For the proof use $K=\mathscr C^\top+q\mathscr C$ of oneblock.md, which has entries $K(z,w)=2(w+z/d)/(z^2+dzw+w^2)$. The pairing $\mathbf1^\top K^{-1}\mathbf1$ works also at odd intermediate sizes. The deletion is immediate by the two poles. The merge has exactly the rank-three Schur-complement proof of oneblock.md with

$$
t_z=z^4,\quad P(z)=(1,z,z^3),\quad Q(w)=2(w^3,-w^2/d,1/d)^\top.
$$

Indeed $P(z)Q(w)=(z^4+w^4)K(z,w)$ and the two merging points have $t=-y^4$. The expansion at infinity again reads the pairing from the $z^{-2}$ coefficient of the conditioned diagonal. In particular these rules apply to both members of any same-center merge in the paired list, and to single paired deletions. The polynomial $D_N J$ has individual degrees at most $2N$ by the same rank-two Pfaffian derivative as in oneblock.md, and $J\sim 2 e^{2ip} x$ for a single pair at center $p$ with $x=\cos 2v\to\infty$. For the leading term use block inversion of $K$, first eliminating the small member whose diagonal is large; for the large member $z$ the conditioned diagonal is $1/z+O(z^{-2})$ and both conditioned constant entries are $1+O(z^{-1})$.

For the two extra pairs of §3 the centered Pfaffian satisfies

$$
D_{N+2}(X,r\mid s,Y)
  \sim \chi(\xi R^2)^{2N+2}D_N(X\mid Y),\qquad
 \chi=E^2+E^{-2}+\xi+\xi^{-1}.                                 \tag{9}
$$

Indeed the small slots $R^{-1}, E^2/(\xi R)$, the middle old slots and the large slots $R,E^2\xi R$ form three even clusters. The limiting Pfaffian of the skew matrix factors by the rank-one constant off-blocks, as in folded.md. The two exterior pair polynomials give $E^2\chi$; the prefactor across the clusters gives
$(\prod Z_i^2)(E^2\xi R^2)^{2N+2}$, and centering cancels both the old-variable excess and the powers of $E$. This leading Laurent calculation holds first at a generic ratio $\xi$, then by polynomiality at the stated one.

Let an alternative real numerator at the indicated real spectators and imaginary displacement have the same individual degree $2(N+2)-1$ bound, same-group permutation symmetries and single and double deletion and merge rules as $D_{N+2}S$. Suppose (6) to bounded error relative to $V$, and (7), hold for its ratio to $D_{N+2}$. At a first discrepancy the same root count as in folded.md permits only balanced sizes $m=n$ including the two new sites. Divide the discrepancy by the same-group factors $B_m(X,r)B_m(s,Y)$ of that note. Its quotient is multiaffine and real, so boundedness along the ray $y/x\to\xi\notin\mathbb R$ forces it to be independent of $x=\cos 2r,\ y=\cos 2s$. Here the ratio $B_m B_m/D_{N+2}$ has limit a nonzero real factor divided by $\chi$, by (9). Since $\Im(1/(B\chi))\ne0$ at $E=1$ and hence near it, the projected equality (7) kills the remaining constant. This works also for $m=n=1$ if both large-pair rules hold in that case. Equality for general displacement follows by analytic continuation.
