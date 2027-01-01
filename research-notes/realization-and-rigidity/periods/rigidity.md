# Energy rigidity for two elliptic periods

**Willy Nilsson, with substantial AI assistance**  
Research draft, January 2027. No claim of priority or independent verification.

## Result

Let $u_j$ be meromorphic functions on complex tori with commensurable period lattices $\Lambda_j\subset\mathbf C$, $j=1,2$. We use the same complex coordinate on their common cover. Consider

$$
                    y''=(k^2+u_j)y .
$$

Write $S_j=k+O(k^{-1})$ for the formal solution of $S_j'+S_j^2=k^2+u_j$, with the prime here denoting the spatial derivative. Assume each coefficient of $S_j\,dz$ has zero residue at every pole. This holds, for example, for potentials even at each of their poles. It includes arbitrary constants plus

$$
             \sum_{e\in\frac12\Lambda_j/\Lambda_j}
                    s_{j,e}\wp_{\Lambda_j}(z-e)
$$

with arbitrary complex coefficients. The hypothesis gives additive formal periods $p_{j,T}=\int_T S_j\,dz$ on the lattice. Indeed, puncture loops integrate to zero. Extend the maps real-linearly in $T$.

**Theorem 1.** Suppose a single formal series $\chi(k)=k+O(k^{-1})$ satisfies

$$
                  p_{1,T}(k)=p_{2,T}(\chi(k))                       \tag{1}
$$

for two real-linearly independent $T$. Then for some $d_0\in\mathbf C$

$$
                    \boxed{\quad\chi(k)^2=k^2+d_0.\quad}             \tag{2}
$$

At every common period $T\ne0$, let $X_{j,T}(\lambda)$ be the monodromy trace along a fixed pole-free straight translate of $T$, with $\lambda=k^2$. Then

$$
                X_{1,T}(\lambda)=X_{2,T}(\lambda+d_0)
                 \qquad(\lambda\in\mathbf C).                        \tag{3}
$$

No convergence assumption on either period map is required. The theorem concerns the common spectral coordinate. Isospectral potentials can of course differ.

One application starts with a nonzero common period $U$. In each system use $p_{j,U}/U$ itself as a new formal variable $P$ by reversion. If the period on a transverse $V$ is the same series in $P$ for both systems, the two squared energies at fixed $P$ differ by a constant. Indeed composition of the two changes of variable gives (1). Thus even after eliminating the full spectral parameter, equality of a single transverse series has a rigid meaning.

The proof is independent of any description of the Borel singularities or of special identities for the four-punctured sphere. The main quantitative step is that the Borel transform of $\chi-k$ is entire of order at most $1+d/2$, where $d$ bounds the pole orders of the potentials. It has exponential type along every lattice ray. These two facts together force convergence of $\chi$. Two actual traces then rule out every convergent reparametrization except (2). The second step is a separate theorem. It recovers the ratio of two unknown marked periods from a common germ of their parametrized trace curves.

One formal period would never suffice. For example take $u_1=\wp$ on a rectangular lattice, $u_2=0$, and $U$ a positive real period. Put $m=U^{-1}\int_U u_1$, $n=U^{-1}\int_U u_1^2$. The recurrence below gives
$\chi=p_{1,U}/U=k+m/(2k)-n/(8k^3)+O(k^{-5})$.
Thus $\chi^2=k^2+m+(m^2-n)/(4k^2)+O(k^{-4})$. On the line translated by half the imaginary period the potential is real and nonconstant, so $n>m^2$.

## 1. Riccati coefficients and a strip estimate

For one potential put $S=k+\sum_{n\ge1}r_n k^{-n}$. The recurrence is

$$
 2r_1=u,\qquad
 2r_{n+1}=-r_n'-\sum_{\substack{a+b=n\\a,b\ge1}}r_a r_b .
$$

These coefficients are elliptic. Subtract the equations for $S(k)$ and $S(-k)$ to get
$S(k)+S(-k)=-\partial_z\log((S(k)-S(-k))/(2k))$. Even-index coefficients are therefore exact derivatives. At a pole about which $u$ is even, odd-index coefficients are even by recursion and have zero residue. This verifies the example in the statement. In particular every formal period is odd in $k$.

For a series $f(k)=\sum_{n\ge1} f_n k^{-n}$ put
$\widehat f(\xi)=\sum_{n\ge1} f_n\xi^{n-1}/(n-1)!$. On a straight ray the inverse transform, when convergent, is $\int e^{-k\xi}\widehat f(\xi)\,d\xi$ directed out from zero.

**Strip lemma.** Let $d\ge 0$ bound the pole orders of $u$. For primitive $W\in\Lambda$ set $L=1+|W|$ and $f_W=p_W/W-k$. There are $C,\delta>0$ depending only on the fixed potential and lattice for which

$$
 \widehat f_W\text{ is holomorphic on }|\Im(\overline W\xi)|<\delta,
 \qquad
 |\widehat f_W(\xi)|
       \le C L^d \exp(C L^{d/2}|\xi|).                               \tag{4}
$$

The Laplace sum along $W\mathbf R_+$ gives the actual correction to the logarithm of a period multiplier divided by $W$ when $\Re(kW)$ is sufficiently large, with threshold allowed to depend on $W$.

*Proof.* Let $A$ denote the area of the lattice and let $N$ be the number of pole classes, replacing zero by one. The transverse coordinate $\Im(\overline Wz)\bmod A$ parametrizes the lines of slope $W$ on the torus, since $W$ is primitive. Choose a line through $z_0$ midway in a largest gap between pole coordinates. In the variable $t$ of $z=z_0+tW$ the strip

$$
             |\Im t|<a_W=A/(4N|W|^2)
$$

stays at Euclidean distance at least $A/(4N|W|)$ from every pole in the $z$-plane. Thus $v(t)=W^2u(z_0+tW)$ is $1$-periodic and bounded there by $M=C_0 L^{d+2}$, taking $C_0$ fixed and large. If there are no poles one can use any line.

In the scaled variable $s=kW$, the Riccati correction $r$ satisfies
$\partial_t r+2sr+r^2=v$. Its Borel transform $B(t,\eta)$ in $s$ should satisfy

$$
 (2\partial_\eta+\partial_t)B=-B*B,\qquad B(t,0)=v(t)/2,
$$

where convolution is in $\eta$. Solve this by writing $B=\sum_{n\ge0}B_n$ with

$$
 \begin{split}
 B_0(t,\eta)&=v(t-\eta/2)/2,\\
 B_{n+1}(t,\eta)&=-\tfrac12\sum_{j+k=n}
      \int_0^\eta\!\!\int_0^\zeta
       B_j(t-(\eta-\zeta)/2,w)
       B_k(t-(\eta-\zeta)/2,\zeta-w)\,dw\,d\zeta .
 \end{split}                                                         \tag{5}
$$

All segments are straight. The domain
$|\Im t|+|\Im\eta|/2<a_W$ is preserved in each term. For example $|\Im(\eta-\zeta)|+|\Im w|\le|\Im\eta|$. Let $C_n$ be the Catalan numbers. Integration of the two monomials with factorial denominators gives

$$
              |B_n(t,\eta)|
               \le \frac{C_n M^{n+1}}{2^{2n+1}}
                               \frac{|\eta|^{2n}}{(2n)!}.
$$

The integral of $|w|^{2j}|\zeta-w|^{2k}$ against arclength is $(2j)!(2k)!|\eta|^{2j+2k+2}/(2j+2k+2)!$. The remaining constants obey the Catalan recursion. Thus the series is normally convergent and $|B|\le (M/2)\exp(\sqrt M\,|\eta|)$. Its equation follows by differentiation along the characteristics. The germ at zero is the required Borel transform by uniqueness of the formal recurrence.

The Laplace integral of $B$ on $\eta\ge0$ exists for $\Re s>\sqrt M$ and gives a $1$-periodic solution $r$ of the Riccati equation. Integration by parts and the convolution identity suffice, with derivatives justified by Cauchy estimates on a slightly smaller strip. The multiplier is
$\exp(s+\int_0^1 r(t,s)\,dt)$. The trace is this multiplier plus its reciprocal, since the Wronskian is constant. Rescaling gives

$$
        \widehat f_W(\xi)=\frac{1}{W^2}\int_0^1 B(t,\xi/W)\,dt .
$$

The domain includes $|\Im(\overline W\xi)|<A/(2N)$. Because the shortest lattice vector has positive length, $M/|W|^2\le C L^d$ and $\sqrt M/|W|\le C L^{d/2}$. This proves (4) and the Laplace assertion on the chosen translate.

For any other fixed pole-free straight translate one can use its own strip of positive width, without a uniform bound. Its period series is the same by the residue hypothesis. The two Borel germs therefore agree all along the common ray. The traces agree first in a half-plane in $kW$ and then everywhere by analytic continuation. A multiple $T=nW$ with $n>0$ simply takes the $n$th power of the multiplier. $\square$

The strip lemma also gives full asymptotics on every closed subsector of $\Re(kW)>0$ for a fixed period. This follows by Taylor expansion of the Borel transform at zero, splitting the integral at a small fixed distance. For a finite list of paths on which the potentials vary holomorphically, use fixed smaller strips in the scaled $t$-coordinates on a small parameter polydisk. One can thus differentiate these expansions by Cauchy estimates on smaller domains.

## 2. Borel estimates for changes of variable

Here and below, composition means substitution at infinity. Consider a convex neighborhood of zero in the Borel plane. Assume there
$|\widehat f(\xi)|\le M e^{D|\xi|}$. Formal reversion of $k+f(k)$ gives $k+h(k)$ with

$$
 h=\sum_{n\ge1}\frac{(-1)^n}{n!}\partial_k^{n-1}(f^n),
 \qquad
 \widehat h(\xi)=-\sum_{n\ge1}\frac{\xi^{n-1}}{n!}\widehat f^{*n}(\xi).
                                                                    \tag{6}
$$

This is the Lagrange inversion formula applied first with a dummy coefficient multiplying $f$, then setting that coefficient to one. Each Laurent coefficient uses only finitely many terms. The simplex bound
$|\widehat f^{*n}(\xi)|\le M^n e^{D|\xi|}|\xi|^{n-1}/(n-1)!$ gives
$|\widehat h(\xi)|\le M e^{(D+2\sqrt M)|\xi|}$.

For $g=O(k^{-1})$ satisfying the same initial bound, Taylor expansion gives

$$
 \widehat{g\circ(\mathrm{id}+f)}(\xi)=
      \sum_{n\ge0}\frac{1}{n!}
            \big((-\xi)^n\widehat g\big)*\widehat f^{*n}(\xi),        \tag{7}
$$

where $n=0$ means $\widehat g$. Its $n$th summand is bounded by
$M^{n+1} e^{D|\xi|}|\xi|^{2n}/(n!)^2$. Consequently all the expansions converge normally, and one reversion followed by one composition costs at most $4\sqrt M$ in the exponential rate. Along a ray with these bounds, for sufficiently large positive $\Re(k\xi/|\xi|)$ the Laplace integral of (7) is the corresponding composition of the Laplace sums. Indeed the bounds permit termwise integration and Fubini, and the derivatives in the Taylor formula are those of the outer Laplace sum.

## 3. Convergence of the simultaneous reparametrization

Let $\Lambda_0=\Lambda_1\cap\Lambda_2$, a lattice by commensurability. By real linearity, (1) holds at each primitive $T\in\Lambda_0$. Write $T=n_j W_j$ in $\Lambda_j$, where $n_j>0$ and $W_j$ is primitive. Set $f_{j,T}=p_{j,T}/T-k=f_{j,W_j}$. Then

$$
                 \chi=(\mathrm{id}+f_{2,T})^{-1}
                               \circ(\mathrm{id}+f_{1,T}).
$$

Both estimates (4) hold on $|\Im(\overline T\xi)|<\delta$ with common constants, using $L=1+|T|$ since $|W_j|\le |T|$. Equations (6) and (7) give, with a larger fixed $C$,

$$
        |\widehat{\chi-\mathrm{id}}(\xi)|
           \le C L^d \exp(C L^{d/2}|\xi|)
          \quad\text{on } |\Im(\overline T\xi)|<\delta .             \tag{8}
$$

All these elements agree on overlaps by convexity and the common germ at zero.

For every $\xi$ one can take such a $T$ with
$|T|\le C_1(1+|\xi|)$. To see this, fix a basis $U,V$ of $\Lambda_0$ and write $u=\Im(\overline U\xi)$, $v=\Im(\overline V\xi)$, interchanging them to have $|u|\le |v|$. If $u=0$ use $U$. Otherwise take $n=1+\lceil |v|/\delta\rceil$. Among the fractional parts of $j u/v$ for $0\le j\le n$, two lie in one of $n$ equal subintervals. Hence some $1\le p\le n$ and $|q|\le n+1$ give $|pu-qv|\le |v|/n<\delta$. Use $pU-qV$ divided by its lattice content.

Thus $B=\widehat{\chi-\mathrm{id}}$ is entire with

$$
              |B(\xi)|\le C_2\exp(C_2(1+|\xi|)^{1+d/2}).
$$

On each lattice ray (8) gives exponential type. Take finitely many rays covering the full circle with successive gaps $\gamma<\pi/(1+d/2)$, possible by density of rational slopes. In a sector with bisector $\theta$, the function $B(\xi)e^{-C_3 e^{-i\theta}\xi}$ is bounded on its edges for large enough $C_3$. The Phragmén–Lindelöf principle makes it bounded inside. Equivalently, first multiply by
$\exp(-\varepsilon(e^{-i\theta}\xi)^r)$ with $1+d/2<r<\pi/\gamma$, use the maximum principle, and let $\varepsilon\downarrow0$. This gives a global bound $C_4 e^{C_4|\xi|}$. Cauchy's coefficient bound on circles of radius proportional to the index shows that $\chi-k$ converges in $1/k$ near zero.

For each fixed $T$, (7) applied to (1) now matches the two actual multiplier logarithms for large $kT$ near the positive ray. The Laplace sum of a convergent Laurent tail is that tail itself. Both traces thus agree after the change $k\mapsto\chi(k)$ in an exterior sector. Since $\chi$ is odd by formal reversion of odd series, $\psi(\lambda)=\chi(\sqrt\lambda)^2$ is single-valued near infinity. We obtain
$X_{1,T}(\lambda)=X_{2,T}(\psi(\lambda))$ on an exterior disk by the identity theorem. The final step removes the possible negative powers in $\psi$.

## 4. A trace curve determines its period ratio

The next theorem uses only an elementary growth property of entire functions. Residues and commensurability play no role in it.

**Theorem 2.** For $j=1,2$ let $(U_j,V_j)$ be an ordered pair of nonzero complex numbers with $\Im(V_j/U_j)>0$. Let $F_j=(X_{j,U_j},X_{j,V_j})$ be pairs of entire functions of $\lambda$ satisfying, uniformly as $|k|\to\infty$ in all directions,

$$
        X_{j,T}(k^2)=2\cosh(kT)
                       +O_T(|k|^{-1}e^{|\Re(kT)|}),\qquad T=U_j,V_j. \tag{9}
$$

If $F_2(\psi(\lambda))=F_1(\lambda)$ for a holomorphic germ $\psi$ on any nonempty open set, then

$$
        \frac{U_1}{U_2}=\frac{V_1}{V_2}=a,\qquad
                   \psi(\lambda)=a^2\lambda+d_0
$$

for some $d_0\in\mathbf C$. The order of the two trace components is fixed. Each period is determined only up to sign by (9), so we orient the pairs positively. Simultaneous sign reversal within a pair leaves the conclusion unchanged.

*Proof.* First, (9) holds for the straight-path monodromies of Theorem 1. They are entire in $\lambda$ by the linear ODE on each compact path. Parameterize the path by $t\in[0,1]$ and use the vector $(y,\partial_t y/(kT))$. The free evolution over length $t$ has norm $e^{t|\Re(kT)|}$, by diagonalizing the off-diagonal matrix with entries one. The perturbing matrix has norm at most $C_T/|k|$. Variation of constants and Gronwall give (9).

In general (9) implies

$$
        \log\max(1,|X_{j,T}(k^2)|)=|\Re(kT)|+O_T(1).
$$

For the lower bound use $|2\cosh(kT)|\ge e^{|\Re(kT)|}-e^{-|\Re(kT)|}$ when $|\Re(kT)|$ is large. Real linear independence implies that $F_j$ is proper, with finite fibers since each component is nonconstant. Moreover every simultaneous solution $F_2(\zeta)=F_1(\lambda)$ satisfies $|\zeta|\le C(1+|\lambda|)$, and the same with the roles reversed.

Remove from the $\lambda$-plane the set $S$ of values for which a simultaneous solution $\zeta$ is a critical point of $X_{2,U_2}$. This set is locally finite. Indeed for $\lambda$ in a compact set properness bounds $\zeta$, leaving finitely many possible critical points and only finitely many corresponding roots of the first component equation there. Start the germ off $S$.

The germ continues along every path in the complement. At any proposed stopping point compactness gives a convergent subsequence of lifted values. At its limit $X_{2,U_2}'\ne0$. The inverse function theorem supplies a single local branch on a disk containing the final part of the path, agreeing at a sufficiently late point. The other equation persists by the identity theorem. There are finitely many continued germs at each point, since a value determines a germ there. Continuation permutes them bijectively along loops. In particular every $\lambda\notin S$ admits a simultaneous solution.

Choose a closed sector of positive opening in which $|\Re(kT)|\ge c |k|$ for both $T=U_1,V_1$. Put $\lambda=k^2$, $\zeta=l^2$. For any simultaneous solution and each pair $(T_1,T_2)=(U_1,U_2),(V_1,V_2)$, the corresponding $|\Re(lT_2)|$ differs from $|\Re(kT_1)|$ by a bounded amount. The leading exponentials in (9) then give

$$
      l=\epsilon_T(T_1/T_2)k+2\pi i n_T/T_2+O(1/|k|),
           \qquad \epsilon_T\in\{1,-1\},\quad n_T\in\mathbf Z .
$$

Indeed $|l|\asymp |k|$, and after the dominant signs are chosen the ratio of the two exponentials is $1+O(1/|k|)$. The constants are uniform on the sector.

Put $a=U_1/U_2$ and $b=V_1/V_2$. Subtraction places
$(\epsilon_U a-\epsilon_V b)k$ within $O(1/|k|)$ of the discrete lattice
$D=2\pi i(\mathbf Z/U_2+\mathbf Z/V_2)$. There are arbitrarily large $k$ in the sector, $k^2\notin S$, at fixed positive distance from all the lattices $D/(\epsilon_U a-\epsilon_V b)$ for which the denominator is nonzero. Indeed each has $O(R^2)$ points in the disk of radius $3R$. Removing sufficiently small fixed disks about those points leaves positive area in the annular sector $R<|k|<2R$, and the exceptional set is locally finite.

For such $k$ every simultaneous solution must have $\epsilon_U a=\epsilon_V b$. Since a solution exists and the pairs are positively oriented, $a=b$. The signs now agree and the same subtraction implies $n_U/U_2=n_V/V_2$ by discreteness. Both integers are zero by the nonreal ratio. Hence **all** the solutions have $\zeta-a^2\lambda=O(1)$ on this unbounded sequence.

The elementary symmetric functions of $\zeta-a^2\lambda$ over the finite set of continued germs are single-valued holomorphic functions off $S$. They are locally bounded there and across $S$ by the preceding growth estimate on $\zeta$. Their extensions are entire of polynomial growth, hence polynomials. Since they are bounded on an unbounded sequence, they are constant. The given germ of $\zeta-a^2\lambda$ must therefore be constant. $\square$

Theorem 2 applied to two independent common periods in §3 gives (2) with $a=1$. Equation (3) follows for each common period by the identity theorem. This completes the proof of Theorem 1.

A common germ is essential. For the free traces with $U=1$, $V=i$, take $k=\pi(m+in)$ and $l=\pi(m-in)$ with integers $m,n$. The pairs of traces at $k^2$ and $l^2$ coincide, yet $|k^2-l^2|=4\pi^2|mn|$ can be arbitrarily large. This explains the choice of a sequence avoiding the exceptional lattices.

Even for the free equation, one actual trace alone admits nonlinear local reparametrizations, for example $\psi(\lambda)=(\sqrt\lambda+2\pi i/T)^2$.

## Context and scope

The single-direction Riccati construction has close precedents. N. Nikolaev, [*Exact Solutions for the Singularly Perturbed Riccati Equation and Exact WKB Analysis*](https://arxiv.org/pdf/2008.06492v2), Lemma 5.6, especially (P5) and the proof at (55)–(59), treats a nonlinear Borel transport equation, successive approximations and periodicity. His [*Existence and Uniqueness of Exact WKB Solutions for Second-Order Singularly Perturbed Linear ODEs*](https://arxiv.org/pdf/2106.10248v2), Corollary 5.24 and Proposition 5.26, discusses closed trajectories and monodromy. For elliptic potentials compare W. He, [*Spectra of elliptic potentials and supersymmetric gauge theories*](https://arxiv.org/pdf/1904.02088v3), §§2.1 and 3.1, and D. Darrow, E. Chen and A. Zitzewitz, [*Large Eigenvalues of the Heun Equation*](https://arxiv.org/pdf/2412.07932v4), Lemma V.2, (28)–(29).

For a pointwise inverse question, compare Z. Chen, T.-J. Kuo and C.-S. Lin, [*The geometry of generalized Lamé equation, III*](https://arxiv.org/pdf/2009.00840v1), Definition 1.2 and Theorem 1.3, which treats global monodromy data for specified integer couplings and fixed lattice. Theorem 2 above treats an analytic germ of a pair of trace functions.

The issue addressed here is how to recover the energy coordinate when it has been removed from two simultaneous formal periods. The estimates in (4) and (8) keep their dependence on the primitive direction, which is essential in passing from a family of strips to global exponential type. The proof makes no assertion of summability of the individual period series in irrational directions. It does not identify a potential from the spectrum up to any specified transformation group.
