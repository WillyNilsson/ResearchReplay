# Ordered contour formula for arbitrary unpaired gaps

Work in the notation of tracecheck/sewn.md §§1–7. This is finite. We give an ordinary n-variable integral for the spin-vacant part on any unpaired list, and thereby for an arc from a prescribed site to another across an arbitrary intervening list. The order of the intervening list matters. It need not be paired nor have reflection symmetry.

Write $p_a(t)=2\sin(t-a\lambda)$ and $W(t)=p_0p_2/p_1(t)$. For $n$ unpaired sites $u_1,\dots,u_n$, set $w_i=u_i+\lambda/2$. Choose $u_i$ near zero distinct and $0<r<r'<\lambda/3$ fixed, with $|u_i|<r$. The integration variable $z_i$ uses the union of the positive circles centered at $\lambda/2$ of radius r and at $-\lambda/2$ of radius $r'$. Let X be any function holomorphic and nonzero on the closed disks. Put

$$
{\cal I}_n(X)=\oint\cdots\oint
  \prod_i \frac{-2\sqrt2\,X(z_i)\,dz_i}
        {2\pi i\,X(w_i) p_0(z_i-w_i)p_2(z_i-w_i)}
 \prod_{i<j}\frac{p_2(u_j-u_i)p_3(u_j-u_i)W(z_j-z_i)}
                   {p_0(z_i-w_j)p_2(z_j-w_i)}.
$$

All variables use the same union. For the unpaired neutral list use upper bras $L_{\mathbf a}$, lower $R_{\mathbf a}$, $\Delta_{\mathbf a}$ as in sewn.md. Define

$$
X_{-}(u)=1/X(u+\lambda/2),\quad X_0(u)=1,\quad X_+(u)=X(u-\lambda/2).
$$

Then


$$
\boxed{
 {\cal I}_n(X)=\sum_{\mathbf a:\sum a=0} \frac{D_{\mathbf a}}{\Delta_{\mathbf a}}
       (R_{\mathbf a})_{\mathbf0}\prod_j X_{a_j}(u_j).
 }                                                         \tag{1}
$$

In particular at X=1 this is the centered vacuum Pfaffian $P(u)$. For X any rational product in the sines giving regular values at all relevant points we use continuation from generic locations, including continuation of the algebraic formula in the $u_i$'s.

## Proof

Extend the bras to arbitrary charge by the same sorting and conventions. Put

$$
\widehat R_{\mathbf a}= D_{\mathbf a}R_{\mathbf a}/\Delta_{\mathbf a},
 \qquad D_{\mathbf a}=(\mu/q)^{\# +}\prod_{i<j}T_{a_i,a_j}(u_j-u_i)
$$

using the factors of sewn.md (6), whether or not the word is neutral. As in that note, these rescaled bras transform exactly under simultaneous permutation of labels and angles, by lower braids. The diagonal component is

$$
{\cal A}_{\mathbf a}=(\mu/q)^{\# +}\prod_{i<j} f(a_i,a_j;u_j-u_i),
\qquad
 f(\cdot,\cdot;t)=
 \begin{pmatrix}
 p_2p_3&-p_3&1\\
 -p_2p_3/p_0 &-p_2p_3/p_1&-p_3\\
 -p_2p_3/(p_0p_7)&-p_2p_3/p_0&p_2p_3
 \end{pmatrix}\!(t).
$$

Indeed $f$ is T divided by the interchange entry of the upper bra whenever the labels are out of increasing order. The order of labels is $-,0,+$.


At an initial slot x project $\widehat R_{d,\mathbf a}$ onto a vacancy and expand the remaining row in $\widehat R_{\mathbf b}$. A nonzero coefficient requires $b_j\le a_j$ for each j. Move that slot last using exchange covariance and pair against $L_{\mathbf b}$: the last spin must be at least $b_j$ and at most $a_j$ by dominance. Hence $d\le0$. If $d=0$ the coefficient at $\mathbf b=\mathbf a$ is the ratio of diagonal entries, $\prod_j f(0,b_j;u_j-x)$. If $d=-1$, exactly one label j has $a_j=b_j+1$.

Write

$$
P_-(t)=-1/p_{-1/2}(t),\quad P_0(t)=p_{3/2}(t)/p_{1/2}(t),\quad
 P_+(t)=-p_{5/2}(t),\qquad S(z)=\prod_j P_{b_j}(u_j-z),\quad w=x+\lambda/2 .
$$

The following residue rule gives all coefficients for fixed $\mathbf b$. Take

$$
\prod_j f(0,b_j;u_j-x)\;
       \frac{-2\sqrt2\, S(z)}
        {S(w)\, p_0(z-w)p_2(z-w)} .                                   \tag{2}
$$

The residue at $w$ gives the diagonal rule. The residue at
$z=u_j-(b_j+1/2)\lambda$ when $b_j=-1,0$ gives the coefficient for the increased label j.

For verification move j immediately after the initial x. In the contraction with $L_{\mathbf b}$, the next spin must be $b_j$, since the first-two partial sum is at least $-1+a_j=b_j$ on the lower bra while the first spin of the shorter upper bra is at most $b_j$. The later spins therefore force both diagonal conditions.


Consequently the two-slot result is multiplied for each spectator $\ell\ne j$ by

$$
f(-1,b_\ell;u_\ell-x)
 \frac{f(b_j+1,b_\ell;u_\ell-u_j)}{f(b_j,b_\ell;u_\ell-u_j)}
   = f(0,b_\ell;u_\ell-x)
           \frac{P_{b_\ell}(u_\ell-z)}{P_{b_\ell}(u_\ell-w)}
$$

by the displayed table. Here the two-slot component of $R$ on the first two sites times the diagonal suffix is indeed the full component, by sorting the suffix first and using dominance on the initial two sites; equivalently use the saturation statement in sewn.md §9 at this split. At $t=u_j-x$, the two-slot scalar is

$$
(\mu/q)^{b_j+1}f(-1,b_j+1;t)
 \frac{B(t)_{(0,b_j),(b_j+1,-1)}}{B(t)_{(-1,b_j+1),(b_j+1,-1)}}.
$$

Substitution of the single braid gives (2) in the two cases, using residues of $P_{b_j}(u_j-z)$ equal to $1/2,\mu/2$, respectively. This proves the rule. The factor $X_{-}(x)\,X_{b_j+1}(u_j)/X_{b_j}(u_j)=X(z)/X(w)$ at a changed label accounts also for the optional test multiplier. The diagonal has ratio one.

Now integrate from $z_n$ backwards. At every suffix the assigned residues of previous variables in that suffix have the following form. A label $b_i=-1,0,1$ means respectively none, just $w_i$, or both $w_i,w_i-\lambda$ among those positions.


At the current $z_i=z$, the cross part of the integrand with all later slots, grouped according to the assigned positions, is exactly

$$
\prod_{j>i} f(0,b_j;u_j-u_i)
        \frac{P_{b_j}(u_j-z)}{P_{b_j}(u_j-w_i)} .
$$

Indeed at slot j start with
$p_2(u_j-u_i)p_3(u_j-u_i)/p_0(z-w_j)$;
multiply by $W(v-z)/p_2(v-w_i)$ for each assigned point $v$ of that slot. The three resulting entries agree by substitution.

The factors involving earlier, still integrated variables introduce no further poles in the current contours. In fact a possible pole at $z=z_h+\lambda$, $h<i$, is outside even when $z_h$ lies on the negative circle, by $r'>r$. Thus the remaining poles come exactly from (2). The rule maintains the suffix description and uniquely extends the spin accounting by adding the initial vacancy. The empty suffix starts the induction, proving (1).

## A single gap

In particular

$$
P(x,U,y)\,q\langle -,0^{\otimes n},+ \mid \Psi(x,U,y)\rangle
    =\mu\prod_i p_3(u_i-x)p_3(y-u_i)\,
      {\cal I}_n\left(\frac{p_{5/2}(y-z)}{p_{5/2}(z-x)}\right).
$$

Here X is displayed as a function of its argument z. In fact the two end labels are forced, since the first test is minus and the last plus. Saturation eliminates those labels, leaving exactly their incident f factors and one $\mu/q$, by their diagonal terms. Those incident factors give the displayed product times the indicated X multiplier. The same proof allows an exterior paired block Z in front of x.


By (5) of sewn.md sum the result over folded labels with weight $\Phi_Z$. For each folded pair $(h,r)$, multiply the exterior factors by

$$
R_-(h;r;x)R_+(h;r;y)\prod_i R_0(h;r;u_i)
$$

in the notation of single-arch.md. Also multiply X by

$$
\prod_{\sigma=\pm}
  \frac{g_c(\sigma h,+;z+\lambda/2-\sigma r)}
       {g_c(\sigma h,0;z+\lambda/2-\sigma r)} .
$$

This is immediate from the unsquared cross table. Thus one may treat two boundary endpoints around any intervening list, including the slit words of slits.md, with a flat complementary interval. The formulas give no uniform asymptotic for these more general gaps yet.
