# An exact amplitude for the half-cylinder deficit

Assume sa7 (3.1) and (4.1), with $\lambda=\pi/8,\ \eta=2\cos(3\lambda)$. Write $h_m(k)$ for the mass of rightward lifted half-plane arches at separation $k$ that stay self-avoiding when projected to circumference $m$, in the units of sa7 §4. In particular this counts just one choice of lift. Then

$$
\lim_{m\to\infty} m^{1/4}\left(1-\eta\sum_{k=1}^{m-1}h_m(k)\right)
      =D_0=\frac43(3/2)^{1/4}\frac{\Gamma(3/4)}{\sqrt{\pi}}
      \simeq 1.02016497864 .                                             \tag{1}
$$

This is a weighted aggregate. In the folded notation the associated unnormalized deficit $J_N$ uses $m=2N$.

## The evaluation vector

Use the projection $P=P^{(m)}$ and modulation $U$ of [the normalization argument](pfaffian.md), on the real variable $v=3t/8$. The Christoffel–Darboux estimate there works unchanged for odd $m$, since the neighboring trigonometric pair rotates by a right angle without changing its antisymmetric product. Set $\alpha=3/8$, and let $p_j$ be the real orthonormal polynomials with weight $\operatorname{sech}(\pi v)$, so $p_j^*(v)=p_j(v)\sqrt{\operatorname{sech}(\pi v)}$. Define

$$
s(v)=\frac83\frac{\cosh(\pi v)\cosh(\pi v/3-i\lambda)}{\cosh(4\pi v/3)},
 \quad g_m(v)=m^{-\alpha}\sum_{j<m}p_j(i\alpha)p_j^*(v).
$$

In fact the left side in (1) before taking limits equals
$2\langle g_m,(PsP+I-P)^{-1}g_m\rangle$, with complex conjugation on the first input. This follows by the real change of polynomial basis in sa7 (4.1), where the moment measure is $\cosh(\lambda t-i\lambda)\,dt/\cosh(\pi t/2)$. The symbol is bounded and uniformly accretive.

We claim

$$
U^*g_m\longrightarrow k(v)=\frac{c_\alpha}{\sqrt{2\pi}(\alpha+i v)}
        \quad\text{in }L^2,\qquad
 c_\alpha=\frac{2^{-1/2+\alpha}}{\Gamma(1/2+\alpha)}.
$$

At $v=i\alpha$ the generating function for $p_j$ gives
$p_j(i\alpha)=i^j c_\alpha j^{-1/2+\alpha}+o(j^{-1/2+\alpha})$.
Use the same subtraction of singularities as for (2) of the normalization proof. Both exponents are less than one, and the weaker singularity has coefficient $O(j^{-1/2-\alpha})$. Thus $\|g_m\|_2^2\to c_\alpha^2/(2\alpha)=\|k\|_2^2$. On compact real $v$-intervals substitute the two-term formula for $p_j^*$. The nonalternating term is

$$
m^{-\alpha}\frac{c_\alpha}{\sqrt{2\pi}}
   e^{i(v\log2-\arg\Gamma(1/2+iv))}
   \sum_{1\le j<m} j^{\alpha-1+iv}=U k(v)+o(1).
$$

The alternating term is $o(1)$ by partial summation, and the errors are $o(1)$ uniformly there. Compact convergence gives weak convergence after modulation, and comparison of norms yields the claim.

The strong projection limit $U^* P U\to H_-$ now gives a limit equal to

$$
2\langle k,T_{H_-}(s)^{-1} k\rangle ,
 \qquad T_{H_-}(s)=H_-sH_-|_{\operatorname{ran}H_-}.                       \tag{2}
$$

Here $H_-$ projects to negative Fourier frequencies. The limit of the inverses follows from uniform accretivity and the strong convergence of the operators extended by one on the complementary subspace.


## Half-line factorization

With $f=\log s$ on the accretive branch, (2) equals

$$
\frac{c_\alpha^2}{\alpha}
    \exp\left(-\int_\mathbb R\frac{\alpha f(v)}{\pi(\alpha^2+v^2)}\,dv\right).   \tag{3}
$$

First cut off $f$ smoothly at large distances using a cutoff with values in $[0,1]$. The resulting multipliers after exponentiation remain uniformly accretive, and the compressed inverses converge strongly as the cutoff is removed. For smooth compactly supported $f$, split it into $f_++f_-$ by Fourier sign. Then $T_{H_-}(s)=T_{H_-}(e^{f_+})T_{H_-}(e^{f_-})$, each factor inverted by negating its exponent. The vector $k$ is proportional to the evaluation kernel of the lower Hardy space at $-i\alpha$, directly by Fourier transformation. Consequently the inverse right factor acts on the left evaluation by $e^{-f_-(-i\alpha)}$ and the inverse left factor acts on $k$ by $e^{-f_+(i\alpha)}$. The sum of the two evaluations of $f_\pm$ is its Poisson integral, giving (3).

Let $c_*=\frac43\log(4/3)+\frac13\log3$, and use

$$
F_a(u)=\log\Gamma(1/2+4u/3)-\log\Gamma(1/2+u)
               -\log\Gamma(a+u/3)-c_* u.
$$

Use logarithms real on the positive axis. These functions are holomorphic on the right half-plane and grow only logarithmically up to its boundary by Stirling's formula. Their Poisson formulas follow, for instance, by the half-disk Dirichlet formula with the contribution of the large arc vanishing at each fixed point by this growth bound. The gamma reflection formula gives

$$
f(v)=\log(8\pi/3)+F_{5/8}(iv)+F_{3/8}(-iv).
$$

The two sides agree at 0 and are continuous. Therefore the exponential of the integral appearing with a minus in (3), taken here with a plus, is

$$
\frac{8\pi}{3}\frac{e^{-2c_*\alpha}}
    {\Gamma(7/8)^2\,\Gamma(3/4)\Gamma(1/2)} .
$$

Inserting this in (3) proves (1).


## A consistency check, with an extra hypothesis

Suppose the total **both-lift** kernel $h_m(k)+h_m(m-k)$ on the half-cylinder had the scaling form
$C_0(\pi/\sin\pi u)^{5/4}$ at $u=k/m$ after multiplication by $m^{5/4}$, locally uniformly for $0<u<1$. Suppose also that the half-plane kernel were asymptotic to $C_0 k^{-5/4}$. Then, under the geometric estimates below, saturation and (1) would require

$$
D_0=-\frac{\eta C_0}{2}\,\pi^{3/4}\frac{\Gamma(-1/8)}{\Gamma(3/8)},
 \qquad C_0\simeq0.30719819785 .
$$

Indeed subtract the two lower-cutoff integrals after using symmetry of the two lifts. In the cylinder integral subtract $8\epsilon^{-1/4}$ from the integral on $(\epsilon,1-\epsilon)$. The remaining constant is the finite part of the beta integral, as also follows by one integration by parts.

Here is endpoint control using the other working notes. At separation $1\le k<\epsilon m$, a lost rightward arch has width at least $m$. The sum for arches of height below $m/L$ is at most $C(m/L)^{-1/4} e^{-cL}$ for $L$ large by [the exponential estimate](../tracecheck/exponential-row.md) (1), since the projection meets at least order $L$ boxes there. For height at least $m/L$, the two-arm peak count in [the marked arch proof](../tracecheck/seam.md) §6 gives $O((m/L)^{-5/4})$ per separation by summing the height dyads. The estimate uses the displacement atom in one arm independently of how close the marks are, with no upper box restriction required when one uses the peak height as the dyad. This costs $O(\epsilon L^{5/4}m^{-1/4})$ in all. Take first $m\to\infty$, then $\epsilon\downarrow0$, then $L\to\infty$. The other lift over this endpoint window costs $O(\epsilon m^{-1/4})$ by comparison to the half-plane at distance at least $m/2$. This justifies the cutoff. The calculation of $D_0$ itself has neither additional hypothesis.
