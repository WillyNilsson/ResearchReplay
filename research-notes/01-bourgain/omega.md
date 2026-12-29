# Logarithmic obstruction for planar TC

Take finite square grids with Manhattan metric embedded by padding inside the infinite grid. Orient edges positively. Write BV for scalar finitely supported dual face functions with norm $\sum_e|\Delta V_{e^*}|$. Choose orientations so a finite vector flow of zero divergence is $\Delta V_{e^*}$, by exactness. With $H=\ell_2^D$, let $K(D)$ be the least constant in

$$
\|V\|_{H\widehat\otimes_\pi BV}\le K(D)\sum_e\|\Delta V_{e^*}\|_2.
$$


**If planar TC has no finite cotype, then $K(2m)\gtrsim\log m$ for $m=4^k$.** Thus any $o(\log D)$ upper bound, even for the special vector-valued operators below, would solve the problem.

Proof. No finite cotype yields for every $\epsilon>0$ linear $T:\ell_\infty^m\to TC$ on some grid with distortion $\|x\|_\infty\le\|Tx\|\le (1+\epsilon)\|x\|_\infty$, by Maurey–Pisier, density and padding. Choose 1-Lipschitz scalar potentials $f_j$ with $\langle f_j,Te_i\rangle=\delta_{ij}$ by Hahn–Banach and extend. Index $m$ coordinates by $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$. Let $S$ be the $D\times m$ matrix D=2m made of the Walsh basis as rows and the same basis modulated by $(-1)^{x\cdot y}$ on columns. Thus $S^\top S=2mI$, any two rows from different bases have inner product $\pm\sqrt m$ by summing first over x.

Write $P=SS^\top/(2m), Q=I-P, U=Sf/(2m)$, a primal function with $\|\Delta U\|_2\le1/\sqrt2$. For each row $s$, choose a scalar flow $F_s$ attaining transportation norm of $Ts$, pairing with $\Delta f_j$ to $s_j$. Thus $QF=\Delta V$ for dual face function V, and

$$
\sum_e\|\Delta V\|_2\le D(1+\epsilon),\qquad
\sum_e |F_s(e)|\,\|\Delta U_e-\operatorname{sgn} F_s(e)Pe_s\|_2^2\le\epsilon.
$$

The last estimate follows from $(1-a)^2\le2(1-a)$ for $a\in[-1,1]$, applied to every $a=s_j\operatorname{sgn}F_s\Delta f_j$.

Take $\Omega(z)_i=z_i\log(|z_i|/\|z\|_2)$ with continuous zero conventions. Then $\langle\Omega(Pe_s),Qe_s\rangle=(\log m)/8$ directly, since $Pe_s$ has one entry 1/2, m entries $\pm1/(2\sqrt m)$, remaining zero. By uniform continuity at fixed dimension, as $\epsilon\downarrow0$

$$
\sum_e \langle\Omega(\Delta U_e),\Delta V_{e^*}\rangle
= \sum_{e,s}F_s(e)\langle\Omega(\Delta U_e),Qe_s\rangle
\to D(\log m)/8 .
$$

Yet on scalar dual functions v and $\eta\in H$, pairing with $\Delta v\otimes\eta$ costs at most $C\|\eta\|\|v\|_{BV}$, since $|\langle\Omega(a),b\rangle-\langle a,\Omega(b)\rangle|\le (2/e)\|a\|_2\|b\|_2$ by $r|\log r|\le1/e$ on [0,1] and comparing normalized coordinates, and $\langle \Delta U,\Delta v\,\Omega(\eta)\rangle$ sums to zero. This proves the claim.

The corresponding general bound $K(D)=O(1)$ fails already on Euclidean squares. For all nonzero integer frequencies k with $\|k\|_2\le N$ take $V_k=\exp(2\pi i k\cdot x)/\|k\|_2^2$ on the unit square and zero extend, choosing real or imaginary parts. Vector variation is $O(\sqrt{\log N})$ but the nuclear norm is at least $c\log N$ by testing against Fourier coefficients $BV\to L^2\to H$ and the Sobolev inequality. Discretization by arbitrarily fine grids preserves the estimates. This leaves a possible square-root-log gap.
