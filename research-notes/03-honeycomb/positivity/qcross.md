# Cross-fusion of the balanced ambiguity

Use the conventions of [the folded formula](../deformation/folded.md), with the exception that the symbol d here is half the value in that proof. Angles are in radians.
Here b=3λ, q=exp(2iλ), λ=π/8, c=cos b, d=sin(2λ)=1/√2, μ=2c.
This argument uses the periodic polynomial disk vacuum of sa7 §5.2 in the rapidity convention v=−z there, the paired boundary K and its exchange symmetry, and the same-group reduction/degree statements of folded.md. It supplies the missing **spin-side** rule independently of the gas representation.

Let X,Y be any two real lists of rapidities, generic for the moments below. Take r→−i∞ on the imaginary axis and s=b−r. Then

$$
\lim \Re\{ S(X,r\mid s,Y)-S(r\mid s,Y,X)\}=3S(X\mid Y),       \tag{1}
$$

and the complex difference itself stays bounded. This holds for arbitrary sizes, including empty lists. The coefficients in this formula are normalized by the vacuum denominator. Concatenation is by blocks of pairs.

### Single charge

Write $K_0(y)=\langle 00|+k_y\omega^t,\ K_\pm(y)=\ell_y(\langle\pm 0|+\langle0\pm|)$, where $k_y=\sin y/\sin(b-y),\ \ell_y=\sin(b-2y)/\sin(b-y)$.
Write $P_0(X)$ for the product of the $K_0$'s, and $P_\pm(X)$ for the sum replacing exactly one of them by $K_\pm$. Each listed parameter supplies two sites $y,-y$, except explicitly named single sites.

The normalized spin contraction with two unpaired opposite signs, divided by q when the + sign is earlier in the linear list, has an elementary disk meaning. At the other pairs expand each $K_0$ as vacancy or cap. Nonvanishing terms give a single arc between the unpaired sites, with spin coefficient q on the given signs. A loop kills a term. Hence this normalized quantity is independent of the cyclic cut when ordering the two signs accordingly, real on real rapidities, and reflected by reversing the order and negating rapidities. For the latter symmetries one can use polynomial uniqueness by $q^{\pm3}$ interpolation in sa7 §5.2. The paired formulas for $K_0,K_\pm$ are invariant under reversal followed by negation on each pair (with the free signs reordered as above). The pair exchange identities preserve permutations inside each block also with additional spectator sites.

With one extra *single* site r in the gap between the X and Y blocks, define

$$
L=\lim_{r\to-i\infty}
 e^{ir} q^{-1}\langle P_+(X),-,P_0(Y)\mid\Psi(X,r,Y)\rangle .
$$

Inside a vector argument such as $\Psi(X,r,Y)$, X,Y always stand for their pairs. The limit exists by single-site polynomiality and deletion. Reflection and complex conjugation identify $\bar L$ with the same expression with r moved to the end of the list. Indeed reversing, negating and cycling gives $X^\mathrm{rev},Y^\mathrm{rev},-r$, and $-r=\bar r$.

The local movement formula, with $\varepsilon=e^{-ir}\to0$, is

$$
(\langle K_0(y)|\otimes\langle-|)
    B_{23}(r+y) B_{12}(r-y)
  =\langle-|\otimes\langle K_0(y)|
   + i\sqrt2\,\varepsilon \langle0|\otimes\langle K_-(y)|
   +O(\varepsilon^2).                                            \tag{2}
$$

Here B is the normalized braid, namely $\check R$ of sa7. To check (2), its five nonvacant weights at $r\pm y$ in sa7 notation are

$$
A_\pm=i\sqrt2\,\varepsilon e^{\mp iy}+O(\varepsilon^3),\quad
 B_\pm=e^{-5i\lambda} A_\pm+O(\varepsilon^3),\quad
 C_\pm=1+O(\varepsilon^2),\quad D_\pm=q^3+O(\varepsilon^2),\quad
 E_\pm=q^{-3}+O(\varepsilon^2).
$$

The constant part uses $D+q^2E=0,\ DE=1$ at the limit. The only possible linear terms on the input side are $00-$ and $0-0$ by charge and occupancy parity. Their coefficients are $A_++q^{-3} k_y B_-$ and $A_-+k_y B_+$, respectively. Both equal $i\sqrt2\,\varepsilon\ell_y$ to first order since $e^{-iy}-k_y e^{-ib+iy}=\ell_y$ and its conjugate. For propagation past several pairs, the leading term for the all-vacant extra site similarly transports vacancy through $K_0$ unchanged (the single-occupied crossing tends to the swap).

Use exchange to move r through Y to the end. On a linear-order term from (2) drop r by the deletion limit, which is exactly vacancy at order zero. Thus

$$
\bar L-L=i\sqrt2\, S(X\mid Y).                      \tag{3}
$$


### Contracting the cross-fusion

The inner sites of $r,-r,s,-s$ have ascending difference b and insert $|00\rangle+\omega$. The unremoved outer sites $r,t=-s$ have descending difference b. Contracting the two pair bras on the inner insertion gives, for the four choices of marked positions,

$$
\begin{split}
 C_{00}&=\langle00|+\omega^t,\\
 C_{10}&=\ell_r(\langle+0|+k_s\langle0+|),\\
 C_{01}&=\ell_s(\langle0-|+k_r\langle-0|),\\
 C_{11}&=\ell_r\ell_s(\langle+-|+q\langle00|).
\end{split}
$$

By the transpose reduction $C_{00}$ deletes the outer pair. Subtract the second S in (1). The terms using $C_{11}$ cancel exactly, as do terms using $C_{10}$ with a mark in Y. The two remaining one-mark terms use $C_{01}$ with X, or $C_{10}$ with X after moving the cyclic cut. For the latter put the earlier mark at X and flip the free signs, preserving the normalized disk quantity. Since $k_r k_s=1,\ \ell_s=-k_s\ell_r$, the difference in (1) is exactly

$$
S(X\mid Y)-2\ell_r (V_{10}+k_s V_{01}),                         \tag{4}
$$

where $V_{10}=q^{-1}\langle P_+(X),-0,P_0(Y)\mid\Psi(X,r,t,Y)\rangle$
and similarly $V_{01}$ uses $0-$ on the two single sites r,t.

### Two-site expansion

Let $a=e^{-2ir}, h=e^{-2it}$ tend to zero proportionally. First allow independent $r,t$; then put $t=r-b$, so $h=q^3 a$. By sa7 §5.2 (5.4) in its small-variable chart, and the two-site expansion following that proof, the common denominator up to an external nonzero factor is $a+h+O((|a|+|h|)^2)$. The numerators after removing $\sqrt a,\sqrt h$, respectively, have zero constant term. At $h=0$ the first has linear term $aL$ by single-site deletion, and at $a=0$ the second has linear term $hL$. Both vanish on the *opposite* slope $h=q^{-3}a$ by the direct ascending cup insertion. Consequently

$$
V_{10}=\sqrt a\,\frac{(a-q^3 h)L+O((|a|+|h|)^2)}
                            {a+h+O((|a|+|h|)^2)},\qquad
 V_{01}=\sqrt h\,\frac{(h-q^{-3}a)L+O((|a|+|h|)^2)}
                            {a+h+O((|a|+|h|)^2)} .
$$

All square roots are on the indicated sheets. Now $\sqrt h=e^{ib}\sqrt a$, $k_s\to-e^{-ib}$, $\ell_r\sqrt a\to1$, so

$$
\lim \ell_r(V_{10}+k_s V_{01})=-(q^3-q^{-3})L=-i\sqrt2\,L.
$$

Combining (4) and (3), the limit of the complex difference is $S(X\mid Y)+2i\sqrt2 L$. Its real part is $3S(X\mid Y)$, proving (1).

### Uniqueness implication

Suppose a second real-polynomial numerator with the same denominator, symmetry, degrees, and same-group reductions obeys (1) and boundedness. At the least discrepancy N, the counts in folded.md force $N=2m$ balanced. Assume the base $m=1$ fixed. Write $x=\cos 2r,\ y=\cos 2s$, and write $B_m$ for the product of deletion and same-group factors in one group. Individual degree alone gives the discrepancy numerator in the form
$B_m(X,r) B_m(s,Y)(A+Bx+Cy+Exy)$, where A,B,C,E are real at real spectators independent of r,s. Indeed all same-group vanishing factors divide the discrepancy, leaving a multiaffine polynomial. No total degree estimate is necessary. The second term S in (1) is unbalanced and agrees already. Along the cross-fusion $y/x\to q^{-3}$. The folded determinant formula or two-site Pfaffian clustering gives

$$
D_N(X,r,s,Y)\sim 4^{2N-2}(xy)^{2N-3}(x+y)^2\,D_{N-2}(X,Y) .
$$

For example, insert $D_N=C_N\prod D(x_i,x_j)\det G/\Delta^2$ with product over ordered i,j and $C_N=4^{N(N-1)/2}(2/(1+d))^N$; obtain the leading homogeneous polynomial in x,y first at generic ratio, using the $2\times2$ large block of G, then evaluate the polynomial at $q^{-3}$. In particular
$B_m(X,r) B_m(s,Y)/D_N$ has nonzero real limit for generic real spectators, since each B has leading degree $2N-2$ and $xy/(x+y)^2\to(2+q^{-3}+q^3)^{-1}$.
Boundedness forces $E=0$ and $B+q^{-3}C=0$, hence $B=C=0$ by reality. Then (1) forces $A=0$.
