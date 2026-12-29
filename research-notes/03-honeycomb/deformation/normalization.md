# Strip normalization and numerical test

In an infinite strip of $N$ triangular bands use port spacing 1, physical height $H=\sqrt3N/2$ and bottom source 0. Put $B_N=\sum_{b\ \mathrm{top}} Z(0,b)$ and $m_N=\sum_{j\ge1}jZ(0,j)$ for bottom return ports $j$. Under conformal covariance of the unnormalized kernel, the exponential map from the strip predicts upper and lower densities proportional to
$$
\left(\frac{\pi}{2H}\right)^{5/4}
\cosh^{-5/4}\!\left(\frac{\pi x}{2H}\right),\qquad
\left(\frac{\pi}{2H}\right)^{5/4}
\left|\sinh\!\left(\frac{\pi x}{2H}\right)\right|^{-5/4}.
$$
With a common microscopic normalization and sufficient tail and near-source control this gives
$$
R_N=\frac{2\sin(3\pi/8)m_N}{H B_N}\longrightarrow 1.
$$
Indeed, for $p=5/4$ the two integrals $\int_0^\infty u\sinh^{-p}(u)\,du$ and $\int_0^\infty \cosh^{-p}(u)\,du$ have ratio $\pi/(2\sin(\pi p/2))$ by beta integration and reflection. The factor 2 counts both horizontal directions in $B_N$. This is an amplitude test of the stronger unnormalized route. Even its failure would not by itself disprove convergence of the normalized curve laws.

## Computing the test

The [strip paper](https://github.com/openai/math/blob/main/preprints/Critical-strip-crossing-mass-on-the-honeycomb-lattice-September-26-2026/main.pdf) proves comparability $B_N\asymp N^{-1/4}$ and $m_N\asymp N^{3/4}$ in Theorem 1.1. The following calculation combines its equations (6), (29), (35)–(36) with a different preprint.

1. With $i<j$, let $M_{ij}$ be the product-weighted mass of two vertex-disjoint bridges from adjacent, fixed top ports to bottom ports $i,j$ in order. Reflect the identity in [Prescribed chords, §10.1](https://github.com/openai/math/blob/main/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf#page=40) upside down. Summing over the terminal threshold counts exactly $j-i$ thresholds per pair, so $B_N=\sum_{i<j}(j-i)M_{ij}$.
2. Append one row with spectral parameter $u$ on top. Denote the lower-wall arch moment by $m_N(u)$. With its top ports vacant, a nonempty excursion in the row between lower ports at separation $l\ge1$ weighs $A(u)U(u)B(u)^{l-1}$ in the notation of eq. (6). The row is flat at zero, with $A(0)=1$, $U(0)=B(0)=0$ and $U'(0)=1/\sin(3\pi/8)$. Thus the linear term comes from one adjacent arc. Cutting it leaves the two disjoint bridges. Translate the cut to a fixed location instead of fixing the bottom source. The bottom displacement becomes $j-i$. At fixed $N$ the strip transfer decay and analyticity near the flat row in Lemma 2.3 justify taking the derivative. This gives
$$
 B_N=\sin(3\pi/8) m_N'(0).
$$
3. In the strip paper's notation, $a(u)=\cos(2u-3\pi/8)$. The code differentiates the linear system enforcing the missing harmonics of $Q_X$ with respect to the additional $a$. The chain rule gives the multiplier $2\sin^2(3\pi/8)$. This calculation depends on the cited algebraic identities. See the cross-check of the derivative in [the review](../review/angular-audit.md).

| Bands | $m_N$ | $B_N$ | $R_N$ |
|---:|---:|---:|---:|
| 8 | 1.920317 | 0.558919 | 0.916324 |
| 16 | 3.359082 | 0.475486 | 0.942059 |
| 32 | 5.798858 | 0.402233 | 0.961235 |
| 64 | 9.919410 | 0.339265 | 0.974725 |
| 96 | 13.538272 | 0.306873 | 0.980502 |

The calculations at $N=1,\ldots,6$ agree in both raw moments to within $3\times10^{-14}$ absolute with an independent path enumeration in a strip truncated to columns $-150,\ldots,150$. This check is numerical and includes finite-width truncation. It gives no rigorous error estimate in the infinite strip. Increasing the working precision reproduces the tabulated moments to all 17 reported significant digits of the raw output. The large-$N$ trend is consistent with the predicted limit. It does not settle it.

Run `python3 strip_probe.py 1 2 3 4 5 6 8 16 32 64 96` with `mpmath` installed (tested with version 1.3.0). Columns give $N,m_N,B_N,R_N,N(R_N-1)$ and the flat-row residual. Run `python3 transfer_check.py` with standard Python for the independent enumeration. Its columns give $N,m_N,B_N,R_N$.
