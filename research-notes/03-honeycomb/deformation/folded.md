# A folded trivalent gas for summed cylinder arches

Working exact argument. Assumes the periodic disk-vacuum theorem sa7 §5.2 and uses the gauge and same-block identities from sa7 §5.3 (paper numbering on the preprint). The independent spin cross-fusion calculation in ../positivity/qcross.md forms part of the proof. All angles here are in radians.

## 1. Statement

Write

$$
\lambda=\pi/8,\quad Q=e^{i\lambda},\quad q=Q^2,\quad d=\sqrt2,
 \quad b=3\lambda,\quad c=\cos b,\quad \mu=2c,\quad \rho=(2\cos\lambda)^{-1}.
$$

Thus our $d$ is twice the $d$ in qcross.md. For lists $X,Y$ of lengths $m,n$ put $N=m+n$, let $r_j$ be the concatenated angles, $z_j=e^{2ir_j}$, $x_j=\cos(2r_j)$, and let $V=(r_1,-r_1,\ldots,r_N,-r_N)$. Denote by $D$ the vacuum polynomial $p_{2N}$ of sa7 §5.2 evaluated on the exponentials $e^{2iV}$. Their product is one, so this is already the centered normalization. For the normalized disk vector $\Psi(V)$ use signs of rapidities opposite to those in sa7, and use the orientation basis with $\omega=q|+-\rangle+q^{-1}|-+\rangle$ for a single cup. A closed contractible loop vanishes. The normalizing polynomial is unchanged by the inversion.

At a paired site define bras

$$
K_0(r)=\langle00|+\frac{\sin r}{\sin(b-r)}\omega^\top,\qquad
 K_\pm(r)=\frac{\sin(b-2r)}{\sin(b-r)}(\langle\pm 0|+\langle0\pm|).
$$


Put $P_0(X)=\bigotimes_X K_0$ and $P_\pm(X)$ the same product summed over replacing exactly one $K_0$ by $K_\pm$. Define

$$
S(X\mid Y)=q^{-1}\langle P_+(X)\otimes P_-(Y)\mid\Psi(V)\rangle.
$$

At homogeneity $r_j=0$ this is the sum of all single-arch partition functions joining a port in the first block of $2m$ to one in the second block of $2n$, on a half-infinite cylinder of circumference $2N$. Indeed all other ports must be vacant and each single oriented arc with earlier sign + has spin coefficient $q$, for either winding.

The gas variables $h_j\in\{-1,0,1\}$ have one-body weights

$$
f_-(v)=\mu\frac{\sin(v-\lambda)\sin(2v+5\lambda)}
                     {\cos v\sin(2v+\lambda)},\qquad
 f_+(v)=f_-(-v),\qquad f_0(v)=2\cos(2v)-f_-(v)-f_+(v).
$$

With $p_j(w)=2\sin(w-j\lambda)$ (here only with an angle argument), take the tables of sa7 §5.3

$$
g_0=\begin{pmatrix}
 p_2p_3p_5p_6 & -p_3p_5p_6/p_0 & p_5p_6/(p_0p_1)\\
 p_2p_3p_5/p_0 &p_2p_3p_5p_6/(p_1p_7)&-p_3p_5p_6/p_0\\
 -p_2p_3/(p_0p_7)&p_2p_3p_5/p_0&p_2p_3p_5p_6
 \end{pmatrix},\qquad

 g_1=\begin{pmatrix}
 1&p_5^2&p_5^2p_6^2\\
 p_3^2&p_4^2&p_5^2\\
 p_2^2p_3^2&p_3^2&1
 \end{pmatrix}.
$$

Put $t=0$ on a pair in the same block, $1$ on a cross pair, and let

$$
J_t(a,h;u,v)=g_{t,a,h}(v-u)g_{t,a,-h}(-v-u),\qquad
 \Phi(\mathbf h)=\prod_i f_{h_i}(r_i)\prod_{i<j}J_{t(i,j)}(h_i,h_j;r_i,r_j).
$$

Write $A=\sum_{\mathbf h}\Phi(\mathbf h)$, and let

$$
a_0=2d,\qquad a_\pm=1+d\mp i,\qquad
 W(h,z)=a_h z+\overline{a_h}z^{-1},\qquad
 C(X\mid Y)=\sum_{\mathbf h}\Phi(\mathbf h)\sum_i W(h_i,z_i).
$$

We claim the identities

$$
\boxed{\quad A(X\mid Y)=D,\qquad
 DS(X\mid Y)=\frac{\cos\lambda}{\sqrt2}\left[C(X,Y\mid\varnothing)-C(X\mid Y)\right].\quad}        \tag{1}
$$

The term on the right with one block uses only $t=0$ interactions. All expressions at coincident or singular angles are by continuation. In particular (1) asserts polynomial cancellation in the separate sums, not positivity of their individual terms.

## 2. Interpolation rules for the spin expression

The list variables will be $x_j$. As in qcross.md the disk interpretation gives reality at real parameters, and cyclic symmetry gives $S(X\mid Y)=S(Y\mid X)$. The following reflection identities explain the extra permutation and sign symmetries.


Write $K=K_0+eK_\pm$ with common sign and $e^2=0$ within a block. Use the braid $B$ taking slots $u,v$ to $v,u$ at argument $u-v$, as in the braid computation of folded-cert.py after normalization. The following finite identities are obtained by matrix multiplication:

$$
\begin{split}
 K(r) B(-2r)&=K(-r),\\
 (K(s)\otimes K(r)) B_{23}(r+s) B_{12}(r-s)
 B_{34}(s-r)B_{23}(-r-s)&=K(r)\otimes K(s).
\end{split}                                                     \tag{2}
$$

Thus $S$ is even separately in each angle and symmetric within blocks. The opposite sign choice removes apparent poles at $\sin(b-r)=0$, as the formula then uses $\sin(b+r)$. With the occupied-site sign change of $\Psi$ under a shift by $\pi$, the numerator $DS$ has period $\pi$ in each angle. It is polynomial in the $x_j$, of degree at most $2N-1$ each. Indeed in the centered normalization sa7 (5.4) bounds the degree in $e^{\pm iv}$ for each unpaired angle by $2N-1$ minus its occupancy. The only possible extra power from K, in the $\ell=\sin(b-2r)/\sin(b-r)$ coefficient, requires one occupied slot.

The same-group rules for the normalized $S$ are
* delete a single variable at $x_i=\pm c$,
* delete both at $r_j=r_i+b$,
* merge to $r_i+\lambda$ at $r_j=r_i+2\lambda$.

For single deletion take $r_i=-b/2$ or $(\pi-b)/2$; the vacuum inserts the cup $C_* = |00\rangle+\omega$ up to the occupancy sign in the latter case. The unmarked bra contracts to one and the marked term to zero.
For double deletion or merging, use (2) to order the four slots as $r,-r,s,-s$ with $r+s=b$ or $2\lambda$, respectively. In the first case

$$
(K(r)\otimes K(s))(I\otimes C_*\otimes I)=C_*^\top.
$$

Use inner insertion and then outer transpose reduction. In the second case let $T|0\rangle=|00\rangle+\rho\,\omega$, $T|\pm\rangle=\rho(|\pm0\rangle+|0\pm\rangle)$, $h=\lambda-r$. Use inner insertion $T$ at midpoint $h$ and

$$
(K(r)\otimes K(s))(I\otimes T\otimes I)(I\otimes B(-h-s))
        =K(-h)(T^\top\otimes I).
                                                               \tag{3}
$$

Indeed the ordering after the inner insertion is $r,h,-s$; the braid in (3) recovers it from $r,-s,h$, allowing the transpose reduction. These identities use only the ascending cup and splitter rules of sa7 §5.2 and their transpose versions, the latter obtained from exchange via $C_* C_*^\top$ or $T T^\top$.

## 3. Gas cancellations and reductions

All gas rules here are first at generic spectator values. The symmetry $g_t(-w)=g_t(w)^\top$, with simultaneous charge and argument reversal, gives sign symmetry and permutation symmetry. To see the role of $W$, add an unweighted spectator of charge zero and angle $u$ interacting by $t=0$ with both blocks. At $Z=e^{2iu}\to\infty$,

$$
J_0(h,0;v,u)=Z^2(1+W(h,e^{2iv})/Z+O(Z^{-2})).
$$

Thus the vacuum and first coefficient of this extra interaction recover $A,C$. In checking poles and reductions, one may retain this spectator throughout. Its interactions are regular at generic base poles and it sees the same reductions.


At $v=\pi/2\bmod\pi$ possible simple poles cancel by sign symmetry. At $2v=-\lambda\bmod\pi$ opposite residues from $f_-$ and $f_0$ cancel since the two interactions seen by each spectator agree. This uses the first of the three sa7 identities below. Sign symmetry handles $2v=\lambda\bmod\pi$. Poles at same-group coincidences cancel by permutation symmetry; in considering the other poles between sites one may change signs first. At $r_j=r_i+\lambda$ the only residue pairs are $(-,+),(0,0)$, and cancellation follows from $g_{0,0,0}/g_{0,-,+}=-\mu^2$ there and

$$
f_-(v)f_+(v+\lambda)g_{0,-,-}(-2v-\lambda)
   =\mu^2 f_0(v) f_0(v+\lambda) g_{0,0,0}(-2v-\lambda).
$$

Here and below the one-variable checks follow by substituting the displayed $f$'s and clearing denominators. For clarity, the spectator identities of sa7 §5.3 with angle argument $w$, both $t$'s and any label $a$ are

$$
\begin{split}
 g_{t,0,a}(w)g_{t,0,a}(w-\lambda)
   &=g_{t,-,a}(w)g_{t,+,a}(w-\lambda),\\
 g_{t,-,a}(w)g_{t,+,a}(w-3\lambda)&=p_5(w)^2p_6(w)^2,\\
 g_{t,h,a}(w)g_{t,k,a}(w-2\lambda)&=p_5(w)^2g_{t,h+k,a}(w-\lambda),
\end{split}
$$

where the last line uses $(h,k)=(-,0),(-,+),(0,+)$. There are no further poles in $\mathbb C^\times$ in the $z_i$.


Single deletion at $v=-b/2,(\pi-b)/2$ has only $h=-1$ nonzero and $f_-(v)=2\cos(2v)$. Other sites see the second spectator identity by reflection, giving exactly the scalar of sa7 (5.3) on the paired slots. For same-group double deletion at $v,v+b$ only $(-,+)$ survives with $f_-(v)f_+(v+b)=\mu^2$ and internal factor $g_{0,-,-}(-2v-b)$. For merging at $v,v+2\lambda$ exactly the three labels in the last spectator identity survive, with

$$
f_h(v)f_k(v+2\lambda)g_{0,h,k}(2\lambda)g_{0,h,-k}(-2v-2\lambda)
     =-2p_5(-2v)p_7(-2v)p_5(2v+3\lambda)f_{h+k}(v+\lambda).
$$

In each case this gives the same scalar as two applications of (5.3), one to the unreflected slots and one to their mirrors. In checking the factors, a single unreflected merge contributes $d$ times $\prod 2\cos(w-v-\lambda)$ over the other slots $w$, and $2\cos(w-v-\lambda)=-p_5(w-v)$. A single unreflected deletion contributes $\mu\prod p_5(w-v)p_6(w-v)$. Therefore $A/D$ obeys all three normalized rules. Also $C$ has the same unnormalized reduction but with an extra additive term from the first coefficient of the scalar spectator factor multiplying the reduced $A$. This scalar is independent of the block partition.

## 4. Degrees, clustering and uniqueness

As $z_j\to\infty$, $f_0\sim z_j$, $f_\pm=O(1)$. Each incident $J$ is $O(z_j^2)$, with leading coefficient one if this site has label zero. Thus $A$ has individual degrees in $x_j$ at most $2N-1$.


Take a pair of sites in opposite blocks with $z_u=Z,z_v=\xi Z$ and fixed generic ratio, $Z\to\infty$, and other lists $X,Y$ of total size $M=N-2$. Write $D_*=D(X,Y)$ and

$$
\mathcal L=(z_u z_v)^{2M+2},\qquad \chi=2+\xi+\xi^{-1}.
$$

Then

$$
D(X,u,v,Y)/\mathcal L\longrightarrow\chi D_* .                \tag{4}
$$

To see this use the Pfaffian in (5.3) of sa7 with the small pair first (inverses), finite middle, then large pair. The off-diagonal blocks of its skew matrix tend to matrices of ones. The limiting Pfaffian is a product on the three even blocks, since off-block pairings have zero sum by alternation (two rows of the same block paired outside are identical there). Its prefactor gives $\mathcal L$, times the two pair and middle prefactors. Each pair contributes $p_2(z,w)=z+w$, giving $\chi$. The leading limit holds also at exceptional nonzero ratios by polynomiality, since the finite Laurent polynomial has no higher term at generic ratio.

For $A$ the same limit is $\chi A(X\mid Y)$. Indeed write $e=1$ on the first group and $-1$ on the second. For labels $h,k$ at $u,v$ the relative order after division by $\mathcal L$ is $Z^{-(h-k)^2}$. The leading coefficient of $f_h$ at power $z^{1-h^2}$ is $F_0=1,F_\pm=\mu Q^{\pm1}$. If $h=k$, interactions with each small site cancel to leading coefficient one. The pair coefficients $h=k=0$ and $h=k=\pm1$ are $\chi$ and $-ih\mu^2$, respectively. This proves the limit. The calculation is detailed to the next order in §5.


At a first discrepancy between $A$ and $D$, their difference is divisible by $B(X)B(Y)$, where

$$
B(X)=\prod_{i\in X}(x_i^2-c^2)
  \prod_{i<j\in X}(x_i^2+d x_ix_j+x_j^2-1/2)(x_i^2+x_j^2-1).
$$

Indeed all the corresponding distinct generic roots in each variable follow from §§2–3 by sign symmetry. The factors are coprime across the specified tests. A larger group of size $m>n$ gives $4m-2>2N-1$ roots in each of its variables. Thus only $m=n$ remains, and then the quotient is multiaffine with real coefficients. As the two extra variables in (4) tend to infinity at $\xi=q^{-3}$, the ratio $B(X,u)B(v,Y)/\mathcal L$ has finite nonzero real limit for generic real spectators. By the matching leading limits and induction the quotient vanishes in this limit. If it is $A_0+B_0 x_u+C_0 x_v+E_0 x_u x_v$, with coefficients depending on spectators, boundedness forces $E_0=0$ then $B_0=C_0=0$, since $x_v/x_u\to\xi$ is nonreal. The vanishing limit implies $A_0=0$. This proves $A=D$, starting with empty lists.

Now put $H=\cos(\lambda)(C(\mathrm{all}\mid\varnothing)-C(X\mid Y))/\sqrt2$. The extra terms in its reductions cancel by $A=D$. Its apparent degree $2N$ in one variable also cancels since the leading term can only have its label zero, contributing $a_0$ times the lower $A=D$ to the top coefficient in $z$. Hence $H$ and $DS$ have identical individual degree bounds, symmetry and reduction rules.


At $m=n=1$ set $r+s=b$. Inner ascending cup insertion leaves the reverse outer pair, with arch coefficient $\mu/(2\cos b)=1$. On the inner insertion the two marked bras give $\ell_r\ell_s(\langle+-|+q\langle00|)$. It follows that

$$
DS(r\mid s)=2\ell_r\ell_s\mu^2 p_5(2r)p_6(2r)p_5(r-s)p_6(r-s)
          =H(r\mid s).
$$

The second equality follows by substituting the nine terms
$\sum_{h,k} f_h(r)f_k(s)(J_0-J_1)(h,k;r,s)(W(h,z_r)+W(k,z_s))$ multiplied by $\cos(\lambda)/\sqrt2$. The usual deletion roots leave at most a multiaffine quotient after $B(r)B(s)$, which must vanish since $r+s=b$ yields the irreducible conic $x^2+dxy+y^2-1/2=0$.

For larger sizes the cross-fusion rule of ../positivity/qcross.md says that

$$
S(X,u\mid v,Y)-S(u\mid v,Y,X)
$$

stays bounded as $u\to-i\infty$ along the imaginary axis and $v=b-u$, and its real part tends to $3S(X\mid Y)$ at generic real spectators. In the even variables one may replace $v$ by $-v$, giving precisely (4) with $\xi=q^{-3}$. We show the same rule for $H/D$ in §5. At a first discrepancy between $H$ and $DS$, the larger-group root count leaves $m=n\ge2$; $S(u\mid v,Y,X)$ is therefore already determined. The quotient after dividing by $B(X,u)B(v,Y)$ must be bounded and tend to zero in real part along this test by (4). The same multiaffine argument forces it to vanish.


## 5. Gas cross-fusion

Let $u,v=u-b$ be the two large sites in §4. In comparing $H(X,u\mid v,Y)$ with $H(u\mid v,Y,X)$, the all-in-one-block term cancels, so we need only $C$ to constant order after division by $\mathcal L$. All calculations below are finite for fixed real generic spectator lists.

Use $C_X,C_Y$ for the sums defining $C(X\mid Y)$ with the mark $W$ confined to the indicated block. Write

$$
U_X=D_*\sum_{j\in X}(z_j+z_j^{-1})
$$

and similarly $U_Y$. Let $D_1$ be the coefficient at $Z^{-1}$ in $D(X,Y,u)/Z^{2M+1}$ for a single large paired site. The three expressions $D_*,D_1,U_X+U_Y$ are independent of the block partition.

The one-body expansion reads

$$
f_h(u)=F_h Z^{1-h^2}(1+\delta_h/Z+O(Z^{-2})),\quad
 \delta_0=-d,\qquad
 \delta_\pm=-(1+d/2)\pm i d/2 .
$$

For a small angle $w$ and label $a$,

$$
J_t(a,h;w,u)=Z^2\,
   [Q^{(4+2a^2)} z_w^{-2a}]^{(-1)^t h}
   \left(1+\frac{d^t\gamma_h W(a,z_w)+\beta_{th}(z_w+z_w^{-1})}{Z}
             +O(Z^{-2})\right)
$$

where

$$
\begin{array}{c|ccc}
 h&\gamma_h&\beta_{0h}&\beta_{1h}\\ \hline
 0&1&0&-2\\
 \pm1&(1+d\mp i)/2&-1\pm i(1+d)&(2+d)(-1\pm i).
\end{array}
$$


Indeed each sine factor at large positive exponential is
$p_j(w)=-i e^{iw} Q^{-j}(1-q^j/e^{2iw})$; use reversal on the second factor of $J_t$.
Define

$$
L_h^X=\gamma_h(C_X+dC_Y)+\beta_{0h}U_X+\beta_{1h}U_Y,\qquad
 L_h^Y=L_h^X\ \text{with X,Y interchanged}.
$$

Let $R_\sigma$ be the small gas $A(X\mid Y)$ with the insertion

$$
\prod_{j}[Q^{4+2h_j^2}z_j^{-2h_j}]^{e_j\sigma},\qquad \sigma=\pm1 ,
$$

where $e_j$ is the group sign of $j$. Add only $u$ to X and use $A=D$, then add it instead to Y. The coefficient at $Z^{-1}$ gives

$$
\mu\begin{pmatrix}Q&Q^{-1}\\Q^{-1}&Q\end{pmatrix}
 \binom{R_+}{R_-}
  =\binom{D_1-\delta_0D_*-L_0^X}{D_1-\delta_0D_*-L_0^Y}.         \tag{5}
$$

For the two large sites $u,v$ with charges $h,k$, respectively, the leading term after division by $\mathcal L$ in the product of gas factors involving these sites is

$$
Z^{-(h-k)^2}\,
 c_{hk}\prod_j[Q^{4+2h_j^2}z_j^{-2h_j}]^{e_j(h-k)},\qquad
 c_{hk}=F_h F_k\,g_{1,h,k}(-b)\,
 Q^{-(2+hk)(h+k)}\,\xi^{hk-k^2}.
$$

Here the second $g_1$ factor in $J_1(h,k;u,v)$ has first relative correction $O(Z^{-2})$, since the combined exponential is $z_u z_v$. In particular $c_{00}=\chi,\ c_{\pm,\pm}=\mp i\mu^2$.


Write $a_{hk}^*=a_h+\xi a_k$. Then

$$
\frac{C(X,u\mid v,Y)}{\mathcal L}
 =Z\,D_*\sum_h c_{hh}a_{hh}^*+\mathcal T +O(Z^{-1}),
$$

where the next term is

$$
\mathcal T=\sum_h c_{hh}
 \left(C_X+C_Y+a_{hh}^*\left(L_h^X+\xi^{-1}L_h^Y+
                      (1+\xi^{-1})\delta_hD_*\right)\right)
       +\sum_{|h-k|=1}c_{hk}a_{hk}^* R_{h-k}.                      \tag{6}
$$

Substitute (5) into (6) and use $Q^8=-1,\ d=Q^2+Q^{-2}$. For reproducibility the row of coefficients of the real part on $D_*,D_1,U_X,U_Y,C_X,C_Y$ is

$$
(-24+16d,\ 4-4d,\ 32-20d,\ 32-20d,\ 6-3d,\ 6-3d).
$$

Thus the leading term depends only on the combined list, and

$$
\Re\mathcal T =3\chi C(X\mid Y)+
          (-24+16d)D_*+(32-20d)(U_X+U_Y)+(4-4d)D_1 .
$$

Subtract the expression with all small sites in Y. Divide by the common $D/\mathcal L\to\chi D_*$, real and nonzero in the limit. The bounded difference and projected real limit are exactly the cross-fusion rule of §4 for $H/D$. This finishes (1).

The gas formula alone does not determine the large-size behavior. In particular signs can strongly cancel in (1). No assumption on homogeneous asymptotics is used here.
