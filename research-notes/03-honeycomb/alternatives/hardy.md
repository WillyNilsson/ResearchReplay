# Boundary-form rigidity via one scalar contact

All results below are conditional reductions. The finite Hermitian positivity and the contact calibration for honeycomb walks have not been proved.

Let $t=3/8,\ \beta=2t=3/4,\ p=2-\beta=5/4$. For a real angle $0<\theta<2\pi$, put $z=e^{i\theta}$, $u(\theta)=e^{it(\theta-\pi)}$, $r(\theta)=|1-z|$. Then

$$
u r^{\beta}=(1-z)^\beta,\qquad u r^{-p}=-z(1-z)^{-p}.
$$

All boundary integrals in circle coordinates use normalized angular measure. For the half-edge chord weight $h_{ab}$, the physical discrete form is $M=I-H$, $H_{ab}=e^{it W_{ab}}h_{ab}$. It is Hermitian since reversal negates winding, and $M1=0$ by the boundary identity. The PSD conjecture means nonnegativity on complex vectors.

## Circle lemma

Let $A(x,y)$ be bounded, real, symmetric and continuous away from the diagonal. Suppose it has a bounded diagonal trace in the weak sense

$$
\lim_{\theta\to 0}\int A(x,x+\theta)\,dx = a.
$$

Let $C>0$. Consider the Hermitian form on smooth periodic functions given by the kernel

$$
M(x,y)=C\,z(1-z)^{-p}-(1-z)^\beta A(x,y),\qquad z=e^{i(y-x)}.
$$

Here the first term is a boundary distribution approached radially from inside, with Fourier expansion

$$
z(1-z)^{-p}=\sum_{k\ge 1}\frac{(p)_{k-1}}{(k-1)!} z^k.
$$

It therefore gives a positive form annihilating the analytic functions $e_n(x)=e^{inx},\ n\ge0$. Its off-diagonal kernel is precisely the negative of the phased model chord kernel. Equivalently, the actual unphased chord kernel off-diagonal is

$$
C r^{-p}+r^\beta A(x,y).
$$

No extra distribution supported on the diagonal is included.

If $M$ is positive semidefinite, then

$$
\boxed{\sum_{n\ge0}q_n\langle e_n,M e_n\rangle=-a\ge0},\qquad
 \sum_{n\ge0}q_n w^n=\frac{1+w}{(1-w)^{1+\beta}}.
$$

All $q_n$ are strictly positive. If $a=0$, the actual kernel equals the model kernel everywhere off-diagonal.

**Proof.** Multiply the sum by Abel factors $s^n$, $0<s<1$. Its value becomes

$$
-\int\!\int A(x,x+\theta)\operatorname{Re}\left[(1-z)^\beta\frac{1+sz}{(1-sz)^{1+\beta}}\right]dx\,d\theta .
$$

The real kernel is an approximate identity of mass one. Indeed its mass is the constant coefficient. Away from the diagonal it vanishes in the limit since $(1+z)/(1-z)$ is purely imaginary. For $s>1/2$, put $d=1-s$. At $|1-z|\le d$ its absolute value is at most $C_1/d$. Elsewhere subtract the value at $s=1$ and integrate the radial derivative, bounded by $C_1 |1-z|^{-2}$ from $s$ to 1. Hence it is bounded by $C_2 d/(d^2+|1-z|^2)$ globally. The asserted weak diagonal limit and monotone convergence of the nonnegative terms give the boxed identity.

If $a=0$, positivity gives $M e_n=0$ for all $n\ge0$ by Cauchy–Schwarz. The model kills these same functions. For almost every fixed $x$, $G_x(z)=(1-z)^\beta A(x,x+\theta)$ has only strictly positive Fourier coefficients, so is an $H^\infty$ boundary function with vanishing constant coefficient. For $0<s<1$, the bounded analytic function $G_x(z)/(1-sz)^\beta$ likewise has zero constant coefficient. Its absolute boundary value is bounded by $2^\beta\lVert A\rVert_\infty$ independently of $s$, since $|1-z|\le2|1-sz|$ on the circle. Passing to the limit shows that the real function $A(x,x+\theta)$ has only strictly positive Fourier coefficients. It is zero almost everywhere, hence everywhere off the diagonal by continuity. ∎

## Smooth-domain pullback and the possible diagonal term

Let $g$ map the disk conformally to a smooth Jordan domain with a smooth nowhere-zero derivative up to the boundary. Lift the physical normal as $x+\arg g'(e^{ix})$, thereby fixing the correct winding. Write $P(x)=g'(e^{ix})^t$ using an analytic branch. For the physical arclength measure the model boundary kernel is

$$
h_0(g(e^{ix}),g(e^{iy}))=C |g'(e^{ix})g'(e^{iy})|^{-p/2}\,r(y-x)^{-p}.
$$

Conjugating the form by taking physical tests $f(g(e^{ix}))=F(x)/P(x)$ changes the off-diagonal kernel to the one in the circle lemma with

$$
A(x,y)=r(y-x)^{-\beta}|g'(e^{ix})g'(e^{iy})|^{p/2}
 \left[h_D(g(e^{ix}),g(e^{iy}))-h_0(g(e^{ix}),g(e^{iy}))\right].
$$

The radial model distribution has $P$ as a null vector since $P$ is analytic. The physical marked-source identity $M1=0$ alone only implies that the pullback full form has $P$ as a null vector. There may be an extra multiplication term $m(x)\delta_{x=y}$. This term is absent if the unrenormalized difference from the model has vanishing near-diagonal mass, including self-energy losses on microscopically different boundaries. Without such control, positivity alone forces only $m\ge0$ by high-frequency testing.

If in physical arclength $s$ the difference from the model is $D(s)|s-s'|^{\beta}+o(|s-s'|^\beta)$, uniformly, then

$$
a=\frac1{2\pi}\int_{\partial D} D(s)|g'(e^{ix(s)})|\,ds.
$$

Consequently the weighted average of the excess contact must be nonpositive, and a matching lower bound forces the full kernel, including every pair of separated endpoints.

## Projective inequality

For a smooth closed boundary, consider any positive reparametrization $s\mapsto\theta(s)$ of winding one. Gauge away the physical angle by multiplying test values by the corresponding unit modulus phase and the arclength Jacobian raised to the exponent $-t$. Suppose in arclength

$$
h(s,s+d)=C |d|^{-p}(1+c(s)d^2+o(d^2)).
$$

The model attached to the angular coordinate $\theta$ has second coefficient $p S(e^{i\theta})/12$, where $S(f)=f'''/f'-(3/2)(f''/f')^2$. This follows by Taylor expansion of the excursion kernel. The finite parts of two such models differ by their integrable off-diagonal difference, with no contact multiplication term. Indeed the only power divergence when truncating at $|s-s'|>\epsilon$ is the common $\epsilon^{1-p}$ coefficient of the model, while a smooth change of cutoff shifts the integral by $O(\epsilon^{2-p})$.

Under PSD with the canonical finite part, the circle lemma then gives

$$
\int c(s)\frac{ds}{\theta'(s)}\le\frac p{12}\int S(e^{i\theta(s)})\frac{ds}{\theta'(s)}.
$$

Put $\theta'=v^{-2}$ for $v>0$ and $\int v^{-2}ds=2\pi$. By integrating by parts, the inequality reads

$$
\int \frac{6c}p\,v^2\,ds\le \int (v')^2\,ds+\frac\pi2.
$$

By homogeneity this says $\int[(v')^2-(6c/p)v^2]\ge-\pi^2/\int v^{-2}$ for arbitrary positive periodic $v$. Taking $v=\sqrt{w^2+\epsilon^2}$ with real smooth antiperiodic $w$, then $\epsilon\downarrow0$, gives nonnegativity of the antiperiodic Hill operator $-\partial_s^2-6c/p$. Here $w$ has a zero because it is real and antiperiodic, so the inverse-square integral diverges. Equality for a smooth positive $v$ with normalized reciprocal square suffices for the corresponding coordinate's exact kernel.

## Why an independent input is needed

Even on the unit disk, positivity and the physical null vector alone leave alternatives. With $C=1$, take a small $b>0$ and set

$$
h(\theta)=r(\theta)^{-p}-b\,r(\theta)^\beta(\beta+2\cos\theta).
$$

It is positive off the diagonal. Its phased $M$-increment is $b(1-z)^\beta(\beta+z+z^{-1})$, with zero constant coefficient and only the positive increment $b$ on the nonnegative Hardy modes, at mode 1. All other Fourier increments are uniformly bounded by a constant times $b$, and the negative Fourier modes of the model have eigenvalues at least one. Thus PSD holds for small $b$, the constant mode remains null, and the contact trace is strictly positive in the energy sign. One must still prove the contact calibration, or exploit more of the discrete walk than positivity and the single-source identity.

## The half-plane normalization follows from PSD

This separate step uses only the one-sided arch estimates and flat sum rule, conditionally available from sa11 Proposition 7.1. Suppose $h_n\downarrow0$, $h_n\asymp n^{-1-\alpha}$ with $\alpha=1/4$, and $2\cos(\phi)\sum_{n\ge1}h_n=1$, $\phi=3\pi/8$. Suppose the Hermitian Toeplitz operator on the flat boundary with diagonal 1 and strictly upper entries $-e^{-i\phi} h_{j-i}$ is positive semidefinite. The latter follows from finite PSD by exhaustion, applied to each fixed finite set of ports. Then the actual amplitude has a limit

$$
\lim_{n\to\infty} n^{1+\alpha} h_n=C\in(0,\infty).
$$


**Proof.** By testing long truncated plane waves, the continuous multiplier

$$
m(k)=2\sum_{n\ge1}h_n f(kn),\qquad
 f(u)=\cos\phi(1-\cos u)-\sin\phi\sin u
$$

is nonnegative for all $k$. Define $F(y)=\int_y^\infty u^{-1-\alpha} f(u)du$. For $0<\Re a<1$ integration by parts with exponential regularization gives

$$
L(a)=\int_0^\infty u^{-1-a} f(u)du
 =\frac{\Gamma(1-a)}a \cos(\phi+\pi a/2).
$$

In particular $F(0)=L(\alpha)=0$, so $F(y)=O(\min\{y^{1-\alpha},y^{-\alpha}\})$. Consequently

$$
\frac12\int_\delta^\infty k^{-1-\alpha}m(k)dk
 = \sum_{n\ge1} h_n n^\alpha F(n\delta)
$$

is bounded independently of $\delta>0$, using the small-argument bound up to $n\le1/\delta$ and the large-argument bound thereafter. The limit $I$ as $\delta\downarrow0$ exists by positivity and is strictly positive since $m$ has mean 1.

To see uniqueness of the asymptotic directly, fix any sequence $R\to\infty$ and consider measures

$$
\nu_R=\sum_{n\ge1} h_n n^\alpha\,\delta_{\log(n/R)}.
$$

Their masses on unit intervals are uniformly bounded. Pass to any vague subsequential limit $\nu$. With $K(x)=F(e^x)$ and $\delta=e^{-s}/R$, exponential tail bounds on $K$ give

$$
\int K(x-s)\,d\nu(x)=I\quad\text{for all real }s.
$$

The Fourier transform $\widehat K(\xi)=\int K(x)e^{-i\xi x}\,dx$ equals $-L(\alpha+i\xi)/(i\xi)$ off zero by integration by parts. At zero its value is $-L'(\alpha)>0$. It has no real zeros, by the explicit cosine formula. Thus the Fourier transform of $\nu$ as a tempered distribution is supported at zero: the convolution identity can first be mollified with a Gaussian so that the convolution kernel becomes Schwartz with the same nonvanishing property. A distribution supported at zero is a finite sum of derivatives of a point mass. Therefore $\nu$ has polynomial density, and the unit-interval mass bound forces it to be constant, equal to $I/\widehat K(0)$. This identifies every subsequence.

It follows that $R^\alpha \sum_{uR\le n\le vR}h_n\to C\int_u^v x^{-1-\alpha}dx$, $0<u<v$, with $C=I/\widehat K(0)$. Taking intervals immediately below and above 1 and using monotonicity of $h_n$ squeezes $R^{1+\alpha} h_{\lfloor R\rfloor}$ to $C$. ∎
