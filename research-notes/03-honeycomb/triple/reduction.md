# Adjacent-strip reduction by divided charges

Working proof. This generalizes the pointwise triple identity in
[three-id.md](three-id.md) to arbitrarily many strands.
The final two-by-two matrix computations are supplied in
[reduction-cert.py](reduction-cert.py), over the exact cyclotomic field.
The only geometric inputs to this note are the ordinary fixed-height strip
decay and finiteness assertions detailed in the first two sections of
three-id.md.

## 1. Statement and indices

Use a strip of $h$ horizontal bands with the critical honeycomb weights.
For $r$ distinct bottom and $r$ distinct top ports in increasing
horizontal order let $T_r[I;O]$ be the partition sum for $r$ mutually
disjoint bridges in the strip, with starts $I$ and ends $O$. These
are strict bridges, with no other external ports. Use the rhombus grouping
$v=\lambda=\pi/8$ in three-id.md. Thus bottom column $a$ has horizontal
coordinate $a$, top column $a$ has coordinate $a-h/2$, and the
horizontal spacing is one.

For every $j\ge2,\ h\ge2j,\ y\in\mathbb Z$,

$$
\boxed{
 T_j[0,\ldots,j-1\,;\ y,\ldots,y+j-1]
 =
 \sum_{x\le y,\ z'\ge y+j}
 T_{j+1}[0,\ldots,j\,;\ x,y+1,\ldots,y+j-1,z'] .}                   \tag{1}
$$

The two freely summed ends flank a specified consecutive inner block.
The displacement of the top block midpoint from the bottom block
midpoint on both sides is $y-h/2$. Reflection about the vertical
line of horizontal coordinate $j/2$ sends the top column index $a$
to $j+h-a$. On the right this reverses the order and replaces $y$
by $h-y$. On the left this does the same after translating one
horizontal unit to the left. It therefore suffices to prove (1) for
$y\ge h/2$, which implies $m=y-j\ge0$. The algebra below in fact
works for every $m\ge0$, without that restriction on the height.
There is no gap multiplier in (1).

## 2. Spin transfer and the two identities sufficient for the result

Here $Q=e^{i\lambda},\ q=Q^2,\ z=Q^3,\ k=Q^6,\ \nu=k^{-2}=i$.
The letter $k$ denotes a phase, not the strand count. We recall
the conventions of three-id.md. A spin word in $\{+,0,-\}^h$ records
the vertical cut, in bottom-to-top order. The three symbols have
charges $1,0,-1$. Use $K=k^{\mathsf m}$, with $\mathsf m$ the
charge operator. A column with lower input $s$ and upper output $t$
acts by $M_{t,s}$, of charge increment $s-t$. In particular

$$
A=M_{0,0},\quad B=M_{0,+},\quad a=M_{0,-},\quad
 C=M_{+,0},\quad b=M_{-,0},\quad D=M_{+,+}.
$$

Columns are multiplied right to left along increasing horizontal
coordinate. Write $L,P$ for the left and right vacua, so
$AL=L,\ PA=P,\ A^\ell\to LP$. We use the convergence of geometric
series on every nonzero charge, justified by the fixed-height bound in
three-id.md. The involution $\star$ is conjugate transpose and reversal
of site order on both sides, so
$A^\star=A,\ B^\star=C,\ a^\star=b,\ L^\star=P$.
In particular $P b^j A^m a^j L=P C^j A^m B^j L$, since either
all-negative or all-positive external arrows simply specifies the
ordered through bridges. The loop weight is zero and each through
strand has net phase one.

The charges $E,F,H,J$ are the sums over sites, dressed by the
earlier-site factors as below. The third column is the local operator
before multiplication by the last-column scalar.

$$
\begin{array}{c|c|c|c|c}
 g&\Delta g&g_{\rm loc}&\text{earlier-site multiplier}&\text{scalar}\\\hline
 E&1&|+\rangle\langle0|+z^{-1}|0\rangle\langle-|&K&e^{-iv}\\
 F&-1&|-\rangle\langle0|+z|0\rangle\langle+|&K&e^{iv}\\
 H&2&|+\rangle\langle-|& K^{-2}&1\\
 J&-2&|-\rangle\langle+|& K^{-2}&1
\end{array}
$$

The horizontal auxiliary spin has scalar one. Thus, writing $\Delta$
also for the two-chain action, one uses
$\Delta g=g\otimes1+K_g\otimes g$ with $K_g$ the fourth column.
The column intertwines these actions from (bottom spin, cut) to
(cut, top spin), by the one-tile check in three-id.md. In particular
$J,H$ commute with $A$ and kill both vacua.

Set

$$
X_0=F+iEJ,\quad r_p=z k^p+i z^{-1}k^{-p},\qquad
 P_1=PC(1-A)^{-1},\quad L_+=(1-A)^{-1}BL,\quad L_1=(1-A)^{-1}CL .
$$

Equations (4)–(6) of three-id.md imply that for $\phi=P_1 C^{j-1}$,
$\phi J=\phi X_0=0$. For any row $\psi$ of charge $j$ with
$\psi J=0$, one has $\psi[A,X_0]=r_j\psi C$.
Here $r_j\ne0$, since $i z^{-2} k^{-2j}\ne-1$.
Consequently the right side of (1) equals $\phi A^m W'$, where

$$
W'=B^{j+1}L_1+\sum_{s=0}^j B^s D B^{j-s}L
                   +r_j^{-1}X_0 B^{j+1}L .                          \tag{2}
$$

Indeed $P_1$ accounts for $z'$. The leftmost top port is before
the bottom block, in that block, or in one of the $m$ intervening
columns. The last case is
$\phi\sum_{d=0}^{m-1}A^d C A^{m-1-d}B^{j+1}L
 = r_j^{-1}\phi(A^mX_0-X_0A^m)B^{j+1}L$.

Put $n=2j-2$. We will construct a charge-$2j$ operator $S_j$
from spin $-j$ to $j$ that intertwines $A$, and a nonzero scalar
$c_j$ such that

$$
S_j a^j L=c_j(1-A)B^{j-1} L_+,\qquad
 S_j^\star W'=\overline{c_j}(1-A)a^jL.                               \tag{3}
$$

Taking the adjoint of the first gives
$P b^j S_j^\star=\overline{c_j}\phi(1-A)$. Hence

$$
\phi A^m W'=
 \overline{c_j}^{-1}P b^j A^m(1-A)^{-1} S_j^\star W'
 = P b^j A^m a^j L.
$$

Thus (3) proves (1).

## 3. Divided charges at the root of unity

This section specifies the divided powers without making any
assumption about semisimplicity. Temporarily take $k$ variable near
$Q^6$, $z^2=k,\ \nu=k^{-2}$, keeping the site scalars fixed.
For a base $u$ use

$$
[d]_u=1+u+\cdots+u^{d-1},\qquad
 G^{[d]}_u=G^d/[d]_u!,\qquad
 \mathcal E_u(xG)=\sum_{d\ge0}x^d G^{[d]}_u.                         \tag{4}
$$

Values at the root mean removable limits. The power-series variable
$x$ is formal. If $BA=uAB$, the Gaussian binomial identity gives
$\mathcal E_u(A+B)=\mathcal E_u(A)\mathcal E_u(B)$, with a formal
variable understood. The factorials at reciprocal bases differ by a
nonzero monomial. For $E,F$ the bases $k^{\pm1}$ and for $H,J$
the bases $\nu^{\pm2}$ give regular divided powers. Indeed the local
summands commute up to exactly those phases, so iterated Gaussian
expansion leaves only single-site divided powers. A single site permits
at most two $E,F$ or one $H,J$.

The divided powers of these four charges still intertwine the physical
column at the root. This is a local assertion by the same coproduct
expansion. On two sites $E,F$ can be applied at most four times,
below the first singular denominator. For $H,J$ only the second
divided power needs a further check, and it switches $--$ and $++$
in one direction. The two diagonal weights are equal and the site
scalars are one. This argument makes **no** use of deformed rhombus
weights away from the physical root.

We also need the two pairs $(R,T)=(H,F),(J,E)$. For either pair

$$
R^2 T-(\nu+\nu^{-1})RTR+TR^2=0.
$$

To see this first on one site, all three terms vanish. The identity
propagates under the coproduct by expansion. In detail let
$\Delta R=R\otimes1+G\otimes R,\ \Delta T=T\otimes1+K\otimes T$.
For $a=\nu$ in the first pair and $\nu^{-1}$ in the second, one
has $G R=a^2 R G,\ G T=a^{-1}T G,\ K R=a^{-1} R K$.
The terms with one $R$ on each side cancel by
$1+a^2=a(a+a^{-1})$, and terms with both $R$'s opposite $T$
cancel by $1-(a+a^{-1})a+a^2=0$. The two remaining terms contain
the original relation on one or the other factor.

For $\epsilon=\nu^{\pm1}$ put $Z_\epsilon=RT-\epsilon TR$.
Then $R Z_\epsilon=\epsilon^{-1} Z_\epsilon R$. Use
$R^{(a)}=R^a/\prod_{l=1}^a(\nu^l-\nu^{-l})/(\nu-\nu^{-1})$,
where the denominator is the product of the individual ratios.
A useful identity is

$$
(Z_\epsilon)^{[d]}_u=
 \sum_{a+b=d}(-\epsilon)^b R^{(a)} T^{[d]}_u R^{(b)}
             \qquad(u=k^{\pm1}).                                   \tag{5}
$$

For a verification, give $T$ degree one and $R$ degree minus two.
The twisted derivation
$\partial W= RW-\epsilon^{\deg W} WR$
satisfies $\partial T=Z_\epsilon,\ \partial^2T=0$.
Applying $\partial^d$ to $T^d$, the product rule gives
$\prod_{l=1}^d(\nu^l-\nu^{-l})/(\nu-\nu^{-1})$ times
$Z_\epsilon^d$. Indeed the order in which the $d$ factors are
hit contributes the sum of $\epsilon^{\binom d2-2\operatorname{inv}}$
over permutations. Expanding instead
$\prod_{l=0}^{d-1}(L_R-\epsilon^{d-2l}R_R)$, with $L_R,R_R$
left and right multiplication, gives (5) by the binomial identity.
This proves regularity and covariance of all of (5). In particular

$$
(Z_\nu)^{[d]}_u R=(Z_{\nu^{-1}})^{[d]}_u R
                        \quad\text{at the root}.                     \tag{6}
$$

In (5) the terms with even $b$ have identical coefficients there,
and $R^{(b)}R=0$ for odd $b$.


## 4. The rising operator

Define

$$
Y=k^3(HF-\nu FH)K^2,\quad
 \mathcal D(x)=\mathcal E_{k^{-1}}(xY)\mathcal E_{k^{-1}}(xE),
 \qquad D_n=[x^n]\mathcal D(x),\qquad S_j=H D_{2j-2}.                 \tag{7}
$$

The extra power of $K$ just changes divided powers by nonzero
monomials and a charge factor. In particular these definitions are
regular and covariant by §3. Since $HE=\nu EH$ and
$HY=\nu YH$, one has $H D_n=\nu^n D_n H$.
We give the complete one-column calculation.

The coproduct of $Y$ is

$$
\Delta Y=Y\otimes K^2+K\otimes Y+
                  k^3(\nu^{-1}-\nu)F\otimes H K^2 .                \tag{8}
$$

On output (cut, top spin), take the row with vacant top. The last
term of (8) never contributes since the top spin can only increase.
For the first two, the Gaussian product has $Y\otimes K^2$ on the
left and $K\otimes Y$ on the right. For $E$ the order is
$K\otimes E$ then $E\otimes1$. These identities hold at the
root by regularity, or first with variable $k$ in the coproduct.
The only way to reach vacant top from an occupied spin is one step
from $-$. The coefficients of the two middle factors then sum
to $z^{-1}-k^3\nu^2 z=0$. Thus the output action is precisely
$D_n$ on the cut with vacant top.

On input (bottom spin, cut), write

$$
T=Y_\ast\otimes K^2 + k^3(\nu^{-1}-\nu)F_\ast\otimes H K^2,
 \quad W=K_\ast\otimes Y ,
$$

where the star subscript denotes the single bottom slot. In this case
$WT=k^{-1}TW$. Thus the four factors of the input action, in
product order, are the $k^{-1}$-exponentials of

$$
T,\quad W,\quad K_\ast\otimes E,\quad E_\ast\otimes1 .
                                                                         \tag{9}
$$

There are no hidden higher divided matrix entries of $T$. Indeed
a term of $T^a$ with $\ell$ second summands has cut factor
proportional to $H^\ell K^{2a}$. The change of the single spin is
$a-2\ell$, so $a\le2\ell+2$. At the root, $H^\ell$ has at
least $\lfloor\ell/2\rfloor$ factors vanishing there by §3, and
$[a]_{k^{-1}}!$ has exactly $\lfloor a/8\rfloor$. For
$\ell\ge2$ the first integer is strictly larger, and the term
vanishes. Only $\ell=0,1$ and $a\le4$ are needed.

Let $M_s=M_{0,s}$, and let $p$ denote the charge of a vector
$\xi$ before $M_s$. In particular, if $H\xi=0$, (9) gives

$$
\begin{split}
 D_n A\xi&=A D_n\xi+
      k^{n-1}(1+k^{n+2+2p})B D_{n-1}\xi,\\
 D_n B\xi&=k^n B D_n\xi ,
 \end{split}                                                           \tag{10}
$$

with negative indices interpreted as zero. For the first equation
the two one-step contributions from the bottom slot are $k^{n-1}$
and $k^3\nu^{-(p+n-1)}$; a second raising of the same vacant
spin is impossible. Taking $p=2-j,\ n=2j-2$ cancels the
coefficient because $k^4=-1$. Since $H^2=0$ at the root and
$H$ commutes with $A$, this proves

$$
S_j A=A S_j\quad\text{on spin }-j .             \tag{11}
$$

Also (10) at $L$ gives

$$
D_0 L=L,\qquad D_1L=(1+q)L_+,\qquad D_n L=0\quad(n\ge2).
                                                                         \tag{12}
$$

The coefficient vanishes at $n=2,\ p=0$, and the rest follows
by induction and invertibility on nonzero spin.

For later use the complete bottom rule of (9) is recorded here.
Write $e_s=\langle s+1|E_\ast|s\rangle,\ f_s=\langle s-1|F_\ast|s\rangle$,
taken as zero at illegal spins. To apply $D_n M_s$, first take
$b$ steps of $E_\ast$ from $s$ to $v=s+b$, with coefficient

$$
e(s,b)=\prod_{t=s}^{v-1} e_t/[b]_{k^{-1}}! .
$$

Then use $a$ steps of $T$, with $\ell$ decreasing steps, from
$v$ to $w=v+a-2\ell$. Define $y(v,a,\ell)$ as the sum of
these step products divided by $[a]_{k^{-1}}!$, using

$$
\begin{array}{c|c}
 t\to t+1 & k^3\nu^{-t}\, y_t,\qquad y_0=1,\quad y_{-1}=-\nu z\\
 t\to t-1 & k^3(\nu^{-1}-\nu) f_t\,\nu^{-2r}
 \end{array}                                                            \tag{13}
$$

where $r$ is the number of remaining steps after the decreasing
one. Only legal spins and $\ell\le1$ are used. The factor
$\nu^{-2r}$ accounts for the increase of cut spin by two.
If $l=n-a-b\ge0$, add

$$
e(s,b)y(v,a,\ell)\ \nu^{-a(p+l)} k^{vl}
                   M_w H^\ell D_l\xi .                               \tag{14}
$$

This follows immediately from (9), since the middle two factors
give $k^{vl}D_l$ before $T$ acts. For an extra $H$ on the
left the last rule is simply

$$
H M_w=\nu^w M_w H+\mathbf1_{w=-1}B .                       \tag{15}
$$


## 5. The adjoint and the falling operator

Define

$$
X=JE-\nu^{-1}EJ,\qquad
 \widehat{\mathcal D}(x;\tau)
   =\mathcal E_k(xF)\mathcal E_k(-\tau x X),\qquad
 \widehat D_N(\tau)=[x^N]\widehat{\mathcal D}(x;\tau).
$$

The letter $X$ here is distinct from $X_0$ of (2).
For the adjoints, on uniform tiles

$$
E^\star=z^{-1}K^{-1}F,\quad F^\star=zK^{-1}E,\quad
 H^\star=\nu^{-1} K^2 J.
$$

At spin $p$, $E^\star=z k^{-p} F$ and
$Y^\star=-z k^{-p}(JE-\nu EJ)$. These adjoint calculations
also hold with $k$ varying on the unit circle, by reversing
the earlier-site multipliers. Taking adjoints of the divided
products and then applying (6) on the rightmost $J$ gives, on
spin $j$ and $n=2j-2$,

$$
\begin{split}
 S_j^\star &= \eta_j \widehat D_n(1)J,\\
 \eta_j&=\nu^{-1} k^{2(j-2)} z^n k^{-n(j-2)+n(n-1)/2}
       =-i k^{4j-6} .
 \end{split}                                                           \tag{16}
$$

There is also a simple right multiplication identity

$$
\widehat D_n(1)J X_0=\nu^{-1}[n+1]_k\widehat D_{n+1}(1)J.             \tag{17}
$$

Indeed $J X_0=\nu^{-1}(F-X)J$. For variable $k$,

$$
EF=k^{-1}FE+z(K^2-1)/(k^2-1),\quad
 X F=k F X+z(k^2+1)J,\qquad X J=\nu^{-1}J X.
$$

The first equality follows from the one-site operators by tensoring,
and the second from the first and $JF=\nu^{-1}FJ$. Induction gives

$$
X^{[a]}_k F=k^a F X^{[a]}_k+
                    z(k^2+1)k^{a-1} J X^{[a-1]}_k .
$$

The second term kills a rightmost $J$ at the root. Collecting the
coefficients of $F^{[b]}_k X^{[a]}_k$ in (17) now uses just
$[a]_k+k^a[b]_k=[a+b]_k$.

For top spin $t=0,+$, denote by $\Phi_{N,t,s}(\tau)$ the result
of applying the coefficient of order $N$ of the coproduct
$\widehat{\mathcal D}$ to the **input** before passing the column
and projecting to top $t$. For input cut spin $p$ one has

$$
\begin{split}
 \Phi_{N,0,s}(\tau)&=\widehat D_N(\tau) M_{0,s}
       +\Lambda(P,N,\tau)\widehat D_{N-1}(\tau) M_{+,s},\\
 \Phi_{N,+,s}(\tau)&=\widehat D_N(\tau) M_{+,s},\\
 \Lambda(P,N,\tau)&=z k^{P-N}(1+\tau k^{N+2-2P}),\qquad P=p+s .
 \end{split}                                                           \tag{18}
$$

Here and below $P$ as a scalar argument means the charge before
the top projection. In fact

$$
\Delta X=X\otimes1+K^{-1}\otimes X+
                        (\nu-\nu^{-1}) E K^{-2}\otimes J.
$$

On output the last term cannot reach $0,+$, since the top spin
can only decrease. The four Gaussian factors of the output, in
product order, have arguments

$$
K\otimes F_\ast,\quad F\otimes1,\quad
             -\tau X\otimes1,\quad -\tau K^{-1}\otimes X_\ast .
$$

A top vacancy can result from $+$ by one step of either exterior
factor, with contributions $z k^{P-N}$ and
$\tau\nu^{-1}z^{-1} k^{1-P}$. This proves (18).


On input let $T'=X_\ast\otimes1+
  (\nu-\nu^{-1}) E_\ast K_\ast^{-2}\otimes J$.
The four factors have arguments

$$
K_\ast\otimes F,\quad F_\ast\otimes1,\quad
               -\tau T',\quad -\tau K_\ast^{-1}\otimes X.            \tag{19}
$$

They are in this order since
$(K_\ast^{-1}\otimes X)T'=k T'(K_\ast^{-1}\otimes X)$.
The same vanishing-count argument as after (9) gives
$\ell=0,1$ for the number of $J$'s from $T'$.
Here is the scalar rule for $\Phi_{N,t,s}$. Take $a$ steps of
$T'$, with $\ell$ increasing steps, from $s$ to $v=s-a+2\ell$.
Use the coefficients

$$
\begin{array}{c|c}
 u\to u-1&x_u,\qquad x_0=1,\quad x_+=-\nu^{-1} z^{-1}\\
 u\to u+1&(\nu-\nu^{-1})\nu^u e_u.
 \end{array}
$$

Let $x(s,a,\ell)$ be the sum of step products divided by
$[a]_k!$. Take $b$ steps of $F_\ast$ from $v$ to
$w=v-b$, with coefficient
$f(v,b)=\prod_{t=w+1}^v f_t/[b]_k!$. For $l=N-a-b\ge0$, add

$$
(-\tau)^a x(s,a,\ell) f(v,b)\, k^{w l}
       M_{t,w}\,\widehat D_l(\tau') J^\ell,\qquad
                  \tau'=\tau k^{-s-w-2\ell}.                          \tag{20}
$$

Indeed $J X=\nu X J$ accounts for $k^{-2\ell}$ in $\tau'$.
Notice that in (20) the letter $t$ is the external top spin.
The initial $J$, when present on the input to (18), first gives

$$
J M_{t,s}=\nu^s M_{t,s}J+\mathbf1_{s=+}M_{t,-}
                  \qquad(t=0,+).                                    \tag{21}
$$


## 6. Cancellation of the free top port

Write $B_e=B+eD,\ A_e=A+eC,\ L_e=L+eL_1$ with $e^2=0$.
Thus $A_e L_e=L_e$ and $J L_e=0$. For any product $V_e$
of such marked input columns ending in $L_e$, its constant
coefficient $V_0$ has some spin $P$, and $V_1=[e]V_e$
has spin $P-1$. Allow a leading $J$, adjusting $P$ accordingly.
For $N\ge0$ set

$$
\tau=-k^{2P-N-3},\quad
 \beta(P,N)=k^{N-P}/\{z(1-k^{-1})\},\qquad
 \mathcal W_N(V_e)=
       \widehat D_{N-1}(\tau) V_1+\beta(P,N)\widehat D_N(\tau)V_0 .
                                                                         \tag{22}
$$

The term of negative index is zero. At $V_e=J B_e^{j+1}L_e$,
$P=j-1,\ N=2j-1=n+1$, one has $\tau=1$ and
$\beta(P,N)=\nu^{-1}[n+1]_k/r_j$.
This last identity uses $k^4=-1$. Hence (2), (16), (17) give

$$
S_j^\star W'=\eta_j\mathcal W_{2j-1}(J B_e^{j+1}L_e).
$$


We give the precise recursion of (22). Commute an initial $J$
through the marked column by (21). On each resulting branch write
the column as $M_{0,s}+eM_{+,s}$, followed by an inner input
$U_e$ of constant spin $p$; now $P=p+s$. In (18),
$\beta(P,N)\Lambda(P,N,\tau)=1$ and
$\Lambda(P-1,N-1,\tau)=0$. Thus the extra top port in
$\mathcal W_N$ combines with the unmarked term to give
$\beta(P,N)\Phi_{N,0,s}(\tau) U_0$. The term with the mark
farther inside gives $\Phi_{N-1,0,s}(\tau)U_1$.
Apply (20) to both. The new charge is $p'=p-2\ell$ and
$l=N-s+w-2\ell$. Therefore

$$
\tau'=-k^{2p'-l-3},\qquad
      \beta(p',l)=k^w\beta(P,N).
$$

The two terms recombine into exactly the same expression (22).
In full, for each choice in (20) add

$$
(-\tau)^a x(s,a,\ell)f(v,b)\, k^{w(l-1)}
                 M_w\,\mathcal W_l(J^\ell U_e).                    \tag{23}
$$

This holds also for $l=0$, when only the unmarked term of
$\mathcal W_l$ contributes. Any $J^2$ gives zero.

At the vacuum, $\mathcal W_0(L_e)=\beta(0,0)L$ and

$$
\mathcal W_N(L_e)=0\quad(N\ge1).
$$

Indeed apply the recursion to $A_e L_e=L_e$. Since $J L_e=0$,
only the vacant term and a single local lowering to $-$ can
occur. The latter has a factor $1-\tau$, which is zero for
$P=0,N=1$. For $N>1$ it multiplies the preceding vanishing
value. Invertibility of $1-A$ on spin $-N$ proves the assertion.

## 7. Two finite scalar recurrences

For clarity, we spell out the entire finite induction behind (3).
The two signs in this section denote the rising and falling rules,
not external arrow choices. For $\epsilon=1$ or $-1$, index
$m\ge0$, deficit $d$, and flag $h=0,1$, define components

$$
\begin{array}{c|c|c}
 \epsilon & n & V_{m,d}^{(h)}\\\hline
 +1&2m+1-2h-d & H^h D_n a^m L\\
 -1&2m-2h-d &\mathcal W_n(J^h B_e^m L_e).
 \end{array}
$$

Negative indices give zero. In either rule a term with emitted
letter $M_w$ has child deficit $d-1+\epsilon w$, by the index
equations in (14)–(15) or (21)–(23). The child flag is the number
of remaining $H$'s or $J$'s. At $m=0$, (12) and (22) give
zero when $d<0$, so induction gives zero for every negative
deficit. Thus if $d=0$ only $w=\epsilon$ contributes, and if
$d=1$ only $w=\epsilon,0$ contribute.

Let $\mathcal M_\epsilon(m,d,w)$ be the two-by-two matrix
with row the input flag, column the child flag, whose entries sum
the corresponding scalar coefficients for $M_w$. For the rising
rule use (14) at $s=-1,p=1-m$, applying (15) if the flag is one.
For the falling rule use (21) first when the flag is one, then
(23) with the resulting $s$ and $\tau=-k^{2(m-2h)-n-3}$.
Branches with two equal tail charges vanish. Omit negative child
indices. Put

$$
M=\mathcal M_\epsilon(m,0,\epsilon),\quad
 N=\mathcal M_\epsilon(m,1,\epsilon),\quad
 R=\mathcal M_\epsilon(m,1,0).
$$

With $B_\epsilon=M_\epsilon$, the two component columns satisfy

$$
V_{m,0}=M B_\epsilon V_{m-1,0},\qquad
 V_{m,1}=N B_\epsilon V_{m-1,1}+R A V_{m-1,0}.                       \tag{24}
$$

For $m\ge1$ let $L^{(+)}=L_+,\ L^{(-)}=L$. The finite
calculation verifies the forms

$$
V_{m,0}=U_m B_\epsilon^m L^{(\epsilon)},\qquad
 V_{m,1}=v_m B_\epsilon^{m-1} L^{(\epsilon)}
           +w_m A B_\epsilon^{m-1} L^{(\epsilon)},                  \tag{25}
$$

with each scalar vector of height two. The initial data are

$$
\begin{array}{c|c|c}
 \epsilon&U_0& V_{0,1}\\\hline
 +1&(1+q,0)^t&(1,0)^t L\\
 -1&(\beta(0,0),0)^t&0.
 \end{array}
$$

At step one put $U_1=M U_0$. For the rising rule set
$v_1=N(1,0)^t,\ w_1=R U_0-v_1$, using $B L=L_+-A L_+$.
For the falling rule set $v_1=R U_0,\ w_1=0$, using $AL=L$.
Thereafter the check at each step is

$$
N w_{m-1}=0,\qquad
 U_m=M U_{m-1},\quad v_m=N v_{m-1},\quad w_m=R U_{m-1}.              \tag{26}
$$


Here are the exact bounds of the scalar check. The matrices in (26)
are periodic in $m$ with period four for rising $m\ge2$ and
falling $m\ge3$. Indeed the exponents in (14), (23) then depend
on $m$ only via powers of $k^{2m}$ and $\nu^m$.
All possible child indices for the retained deficits are already
nonnegative in those ranges, except possibly in a branch with forced
zero coefficient. For rising $m=2$ the minimum is
$2(m-1)+1-2-1=0$; for falling $m=3$ it is
$2(m-1)-2-1=1$.
The supplied exact script verifies the initial steps, (26) up
to $m=6$, and

$$
(U_5,v_5,w_5)_+=\rho (U_1,v_1,w_1)_+,\qquad
 (U_6,v_6,w_6)_-=\overline\rho (U_2,v_2,w_2)_-,\qquad
 \rho=(v_5)_+^{(1)}\ne0 .
$$

Thus (25) follows for all $m$. Finally for $j=1,2,3,4$ the
same script checks

$$
c_j=(v_j)_+^{(1)}\ne0,\quad
 (w_j)_+^{(1)}=-c_j,\qquad
 \eta_j(v_{j+1})_-^{(1)}=\overline{c_j},\qquad
 (w_{j+1})_-^{(1)}=-(v_{j+1})_-^{(1)}.
$$

These equalities propagate by the four-step cycles because
$\eta_{j+4}=\eta_j$. With the definitions of the two rules
this gives precisely (3), completing the proof.

The script uses only cyclotomic field operations, no estimates or
sampled strip values. It can be run with
$\texttt{python reduction-cert.py}$.


## 8. Padded words and an exact first difference

Here is a related universal identity, useful when transporting a
source difference around an arbitrary finite spin tangle. In
particular it applies outside the strip of (1). For this section let
a chain of length $N$ have every site scalar one. Denote by
$u_{j,\ell}$ the word with $j$ consecutive $+$'s after $\ell$
vacancies, all other sites vacant. Put

$$
d_j=(v_{j+1})_-^{(1)},\qquad
 g_j=z(1-k^{-1})\,k^{-j} d_j,\qquad
 Q_{j+1}=g_j^{-1}H^{(j)}\widehat D_{2j-1}(1)J .
$$

Then, for all $j\ge1$ and every valid padding,

$$
Q_{j+1}u_{j+1,\ell}=u_{j,\ell}-u_{j,\ell+1}.                      \tag{27}
$$

To see this apply the input rules (19)–(21) without the output column.
They are the rules (23) but with $k^{wl}$ in place of
$k^{w(l-1)}$. At the front padding $s=0,\tau=1$ and the flag
is one, so only the vacant branch survives, since the local lowering
has coefficient $1-\tau$. At the back padding a flag one gives
zero since $J$ kills the vacuum word. For flag zero the empty suffix
has no positive-index output. This remains true for any number of
back vacancies: to see it, use (20) for a vacancy with child $J$
killing the vacuum and $\tau=-k^{-l-3}$ at index $l$. Only a
vacancy or single lowering is available, and at $l=1$ the latter
has coefficient zero. Thus the same two-word calculation as (25)
applies. Remove the terminal factor $\beta(0,0)$, and multiply by
$k^{-j}$, the product of the extra $k^w$'s over the emitted
letters. The output is $g_j$ times the all-minus analogue of
the right side of (27). The first term was $a^j A$, and the
second was $A a^j$, so in the tensor order where the emitted
letter is first this reads $u_{j,\ell}-u_{j,\ell+1}$ after
flipping. By Gaussian expansion the divided power $H^{(j)}$ flips all

minus signs with coefficient one; here one uses the symmetric
factorial in (5).

For the adjoint, use $A,B,a$ at the flat specialization $v=0$.
These prepend the indicated letter and drop the final letter,
requiring it vacant. In particular $L=0^{\otimes N}$,
$L_+=\sum_{r=0}^{N-1}A^r B L$. Equivalently these are plain
padded-word operations in the next formula. One has

$$
Q_{j+1}^{\star}u_{j,\ell}
 =
 -A^\ell B^j L_+
 +\sum_{r=0}^{\ell-1} A^r B A^{\ell-1-r}(1-A)B^{j-1}L_+.            \tag{28}
$$

Indeed $(H^{(j)})^\star$ gives the all-minus word here, and
$(H D_{2j-1})^\star=\eta'_j\widehat D_{2j-1}(1)J$ on charge
$j+1$, with $\eta'_j=-i k^{2j-2}z^{2j-1}$ as in (16).
The $H$ passes the front vacancies. In commuting $D_{2j-1}$
through them, (10) allows at most one occupied emission, since
$D_{2j-2}$ then commutes with the remaining vacancies. The
coefficients of the first and second terms before dividing by
$\overline{g_j\eta'_j}$ are respectively
$(U_j)_+^{(1)}$ and $i k^{2j-2}(1+k^5)c_j$.
Their ratios are $-1$ and $1$, checked in the same four
residues by the supplied script. The prepending convention is
also valid at the last slot: (10) for the delay operators follows
by using the permutation rhombus at $v=0$, or by restricting
(14) to the flat words with the final truncation.

Equations (27)–(28) are exact spin identities, with no projection
on the outgoing row. In particular $Q_2 Q_3\cdots Q_{j+1}$ sends
the padded $(j+1)$-block to the $j$-th forward difference of
the padded one-particle word, with the convention
$(1-\mathrm{shift})^j$. Covariance transports this difference
through any finite tangle intertwining the divided charges, using
the appropriate site scalars at the output.
