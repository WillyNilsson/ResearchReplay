# A constant in the homogeneous Pfaffian normalization

Working argument for the cylinder calculations. We use only the reduction to a relative moment determinant and the integral evaluation of sa7 §7. Here $m=2n,\ \lambda=\pi/8,\ d=\sqrt2$, and $P_m=p_m(1,\ldots,1)$ is from that paper. Define

$$
B_m=\left[(2+d)\frac23\right]^{m(m-1)}(2/3)^m,\qquad
 f(v)=\log\frac{2\cosh(\pi v)\cosh(\pi v/3+i\pi/6)}
                   {\cosh(4\pi v/3+i\pi/6)} .
$$

The logarithm is principal. Write $\widehat f(\xi)=(2\pi)^{-1}\int e^{-i\xi v} f(v)\,dv$, and $\psi=\Gamma'/\Gamma$. We obtain

$$
\boxed{\quad
 \frac{P_m^2}{B_m(2m)^{5/24}}\ \longrightarrow\
 \exp\left[-\frac1\pi\int_{\mathbb R}
      f(v)\Re\psi(1/2+iv)\,dv+
      \int_0^\infty \xi\widehat f(\xi)\widehat f(-\xi)\,d\xi\right].\quad}        \tag{1}
$$

The right hand side is finite and strictly positive, since $f(-v)=\overline{f(v)}$. Thus the absolute normalization required in the folded formula is fixed to a factor tending to one. The argument does not estimate the numerator of that formula.

## Local asymptotics

After setting $v=3\lambda t/\pi$, the identity of sa7 (7.2) with translated weight gives

$$
P_m^2/B_m=\det(P e^f P|_{\operatorname{ran}P}) .
$$

Here $P=P^{(m)}$ is the orthogonal projection in $L^2(\mathbb R,dv)$ onto polynomials of degree less than $m$ times $\sqrt{\operatorname{sech}(\pi v)}$. Write $p_j^*(v)$ for the corresponding orthonormal functions, with generating function

$$
\sum_{j\ge0}p_j^*(v)z^j
 =\sqrt{\operatorname{sech}(\pi v)}
 (1-iz)^{-1/2+iv}(1+iz)^{-1/2-iv}.
$$

The orthonormality follows by integrating the product of two generating functions by the secant transform. The recurrence follows by multiplying the $z$ derivative by $1+z^2$, giving
$2v p_j^*=(j+1)p_{j+1}^*+j p_{j-1}^*$. We will use the global bound $0\le P(v,v)\le C\log m$ from sa7, obtained by Parseval at radius $1-1/m$.

Put

$$
\Phi_m(v)=v\log(2m)-\arg\Gamma(1/2+iv),\qquad \arg\Gamma(1/2)=0
$$

with a continuous argument. There exist $a,\eta>0$ such that

$$
P(v,w)=\frac{\sin(\Phi_m(v)-\Phi_m(w))}{\pi(v-w)}
              +O(m^{-\eta})\qquad(|v|,|w|\le a\log m).                   \tag{2}
$$

This includes the diagonal. To show it, subtract the two leading Darboux terms from the generating function. For the singularity $z=-i$, freeze the regular second factor at $2^{-1/2-iv}$, and at $z=i$ interchange the roles. The remainder on the unit circle is continuous. Its angular derivative is bounded in absolute value by

$$
C e^{C|v|}\big(1+|z-i|^{-1/2}+|z+i|^{-1/2}\big)
$$

for real $v$, by the first-order vanishing of the unfrozen difference at each singularity. For the derivative in $v$ an additional factor $1+|\log|z-i||+|\log|z+i||$ suffices. Integration by parts bounds both remainders in the coefficient by $Ce^{C|v|}/j$. The frozen coefficient from $z=-i$ is

$$
i^j\sqrt{\operatorname{sech}(\pi v)}\, 2^{-1/2-iv}
 \frac{\Gamma(j+1/2-iv)}{\Gamma(j+1)\Gamma(1/2-iv)} ,
$$

and the other is its conjugate. Stirling's formula uniformly for $|v|\le a\log m,\ j=m,m-1$ gives the ratio of the first two gamma factors as $j^{-1/2-iv}(1+O((1+|v|)^2/j))$. Differentiation of the error costs at most an extra $O(1+\log j)$ in the corresponding absolute estimate, by the differentiated formula or Cauchy's estimate on the logarithmic remainder. Since $|\Gamma(1/2+iv)|^2=\pi\operatorname{sech}(\pi v)$, reducing $a$ gives

$$
p_j^*(v)=\sqrt{2/(\pi m)}\cos(j\pi/2-\Phi_m(v))+O(m^{-3/4})
$$

also for one derivative of the error. The Christoffel–Darboux kernel is $m/2$ times the antisymmetric product of $p_m^*,p_{m-1}^*$, divided by $v-w$. For $|v-w|\le1$ subtract the value at $w=v$ in the error numerator. This proves (2). In particular

$$
\operatorname{Tr}(P fP)=
 \frac{\log(2m)}{\pi}\int f(v)\,dv -
 \frac1\pi\int f(v)\Re\psi(1/2+iv)\,dv +o(1).                           \tag{3}
$$

Here the global bound handles the tails because $f$ decays exponentially. The first coefficient is $5/24$ by the integral calculation in sa7 §7.


## The two edges of the projection

Write $H_+$ and $H_-$ for the orthogonal projections to positive and negative Fourier frequencies. Let $U$ multiply by $e^{i\Phi_m(v)}$. The leading kernel in (2) is that of $L_m=U H_- U^* - U^* H_- U$. Indeed the off-diagonal kernel of $H_-$ is $1/(2\pi i(v-w))$, interpreted as principal value, and the two half-identity terms cancel. We claim

$$
U^*PU\longrightarrow H_-,\qquad U P U^*\longrightarrow H_+
 \quad\text{strongly},\qquad
 \|[P,b]-[L_m,b]\|_{\rm HS}\longrightarrow0                           \tag{4}
$$

for a smooth multiplier $b$ with $b,b'$ exponentially decreasing.

For compactly supported test pairs (2) gives the two weak limits after modulation. In fact $U^{\pm 2}$ are Fourier translations by $\pm2\log(2m)$ times fixed phase multipliers, so $U^{*2}H_- U^2\to0$ and $U^2 H_- U^{*2}\to I$ strongly. Uniform boundedness extends weak convergence to all pairs, and projections converging weakly to a projection converge strongly.

To prove the commutator assertion, first note that for fixed $v$ and fixed $A\ge1$,

$$
\limsup_{m\to\infty}\int_{|v-w|>A}|P(v,w)|^2\,dw\ \le C/A .              \tag{5}
$$

Indeed the total integral is $P(v,v)$. Integrate (2) in square on $|v-w|\le A$. The error in the integral is $o(1)$. There one can replace $\Phi_m(v+h)-\Phi_m(v)$ by $\Phi_m'(v)h$ in the squared sine integral at cost $o(1)$. The difference equals the real part of an oscillatory integral of frequency $2\Phi_m'(v)\to\infty$, with an integrable coefficient since $\exp(2i(\Phi_m(v+h)-\Phi_m(v)-\Phi_m'(v)h))-1$ is independent of $m$ and $O(h^2)$. The full linearized integral is $\Phi_m'(v)/\pi$ for large $m$, with tail at most $C/A$. This proves (5). For $A=1$ the left integral is bounded by an absolute constant uniformly for $|v|\le(a/2)\log m$, since $\Phi_m''$ is uniformly bounded there by the convergent series for $\psi'$. This time one uses the $O(h^2)$ bound directly.

On $|v-w|\le1$ use the Lipschitz bound in the kernel of the commutator and (2) to dominate its squared modulus by $C e^{-c|v|}$ when $|v|\le(a/2)\log m$. Outside that range the global diagonal bound gives a vanishing tail in the squared integral. On $|v-w|>1$ use $|b(v)-b(w)|^2\le2(|b(v)|^2+|b(w)|^2)$, (5), and the preceding uniform bound to localize first one coordinate and then the other. The same localization for $L_m$ follows directly from $|L_m(v,w)|\le 1/(\pi|v-w|)$. The error on compact squares tends to zero by (2), proving (4). In particular $[P,b]$ is bounded in Hilbert–Schmidt norm. All estimates used for boundedness are uniform under common exponential bounds on $b,b'$.


## The constant

Put $s=e^{\tau f}$, $0\le\tau\le1$. These multipliers have real parts bounded below by the same positive constant, as $|\Im f|\le\pi/6$ and $f$ is bounded. For a projection $E$, abbreviate

$$
T_E(a)=EaE|_{\operatorname{ran} E},\qquad
 J_E=(EsE+I-E)^{-1},\qquad Q_E=I-E.
$$

The inverses are uniformly bounded. Subtracting $\operatorname{Tr}(P fP)$ from the logarithmic derivative of the finite determinant gives

$$
D_P(\tau)=\operatorname{Tr}\big(J_P P s Q_P fP\big).
$$

The absolute value is bounded uniformly in $m,\tau$ by using (4) for $s-1,f$, since $PsQ_P=[P,s]Q_P,\ Q_P fP=-[P,f]P$. Moreover

$$
D_P(\tau)\longrightarrow
 \sum_{E=H_+,H_-} \operatorname{Tr}\big(J_E E s Q_E f E\big).              \tag{6}
$$

For clarity, write $[L_m,b]=U[H_-,b]U^*+U^*[H_+,b]U$. Thus each commutator in the trace may be replaced to vanishing Hilbert–Schmidt error by a sum of two modulated fixed Hilbert–Schmidt operators. Other factors conjugated by the corresponding modulations converge strongly with their adjoints, by (4) and the uniform inverse bound. Multiplication against fixed Hilbert–Schmidt factors therefore converges in Hilbert–Schmidt norm, by finite-rank approximation. The two diagonal terms give (6). In each mixed term the relative modulation $U^{\pm2}$ tends weakly to zero. Approximating the fixed Hilbert–Schmidt factors by finite-rank operators shows its trace tends to zero.

For $E=H_+$, write $f=f_++f_-$ by Fourier sign. Both components have integrable Fourier transforms and are bounded. Triangularity gives
$T_E(s)=e^{\tau T_E(f_-)}e^{\tau T_E(f_+)}$.
Indeed the positive-frequency multiplier on the right preserves the range and the negative-frequency one on the left preserves its orthogonal complement. Thus the trace on this edge is

$$
\operatorname{Tr}\left(e^{-\tau T_E(f_+)}T_E(f_-) e^{\tau T_E(f_+)}
                                    -T_E(f_-)\right)
 =\tau\,\operatorname{Tr}[T_E(f_-),T_E(f_+)].
$$

The commutator is $E f_+ Q_E f_- E$, a product of two Hilbert–Schmidt operators, so integrating its conjugates and cycling inside the trace is justified. In Fourier coordinates its trace is
$\int_0^\infty \xi\widehat f(\xi)\widehat f(-\xi)\,d\xi$, by integrating over frequency pairs $x>0>y$ with $x-y=\xi$. The other edge gives the same answer by exchanging frequency signs. The integral of the two factors $\tau$ over the interpolation equals one. Combining (3), (6), and bounded convergence and exponentiating proves (1).
