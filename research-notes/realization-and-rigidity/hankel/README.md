# Hankel determinants and finite monodromy for four elliptic weights

[Research draft](FourWeights.pdf) · [LaTeX source](FourWeights.tex)

The question is how often an elliptic Schrödinger equation with four integer weights has prescribed finite period order as the torus and energy vary. The count is on marked tori with labelled half-periods, including when some weights coincide.

## Proposed results

- **Theorem 1 and Corollary 2.** An exact formula for the marked count for every period order greater than two. The formula determines which orders occur. From five onwards only order six can be absent, and only for a single weight one.
- **Corollary 8.** The count for projective order $R\ge2$ simplifies to $M\Psi(R)-(M+g(g+1))\varphi(R)$. Here $M=\sum n_i(n_i+1)/2$, $g$ is the arithmetic spectral genus and $\Psi$ is the second Jordan totient.
- **Theorem 4 and Section 3.1.** The pre-modular form is a normalized determinant of local derivatives of the Kronecker function. For a single weight $n$ it is a Hankel determinant of size $\lceil n/2\rceil$.
- **Theorem 7.** Explicit leading coefficients and orders at every cusp. The proof separates two horizontal pairs of sites and eliminates finitely many Fourier modes.
- **Theorem 3.** A proof of the period area law using two local matrix logarithms and Liouville's theorem. It allows moving elliptic KdV poles.
- **Section 7.** A bordered determinant for the missing fiber $t+s\tau=0$. The explicit weight-three example distinguishes the closure of the zero divisor from specialization of a meromorphic function. The comparison concerns [arXiv:2404.01879v1, Definition 1.4 and Theorem 1.6](https://arxiv.org/abs/2404.01879v1) only. No claim is made about a journal revision. Real period parameters are unaffected.

## Scope and sources

The classical one-weight count is known. See [Chen, Kuo and Lin, Theorems 1.1–1.3](https://arxiv.org/abs/2105.04734v1), [Wu](https://arxiv.org/abs/2211.03067v2), and [Chou, Wang and Wu](https://arxiv.org/abs/2402.16286v1). The determinant recovers the classical cusp exponents directly. Compare [Lin and Wang, §4](https://arxiv.org/abs/1502.03295v3), [Chen, Kuo and Lin, Theorems 2.4–2.5](https://arxiv.org/abs/1807.07745v1) and [Wang, Appendix A](https://arxiv.org/abs/2604.22175v1). The arguments here require independent review.

## Exact checks

Run with Python 3.10 or later and SymPy.

```sh
python3 hankel.py
python3 cusps.py
python3 fiber.py
```

| Computation | Source | Transcript |
| --- | --- | --- |
| Coefficients through weight parameter $n=6$ | [hankel.py](hankel.py) | [hankel.txt](hankel.txt) |
| 1,040 rational cusp computations and 10,912 tests of the absence criteria | [cusps.py](cusps.py) | [cusps.txt](cusps.txt) |
| Complex exceptional fiber, eigenfunction, Laurent terms and Cauchy sums | [fiber.py](fiber.py) | [fiber.txt](fiber.txt) |

The cusp script expands the entries directly before taking a determinant. It checks the derived leading coefficient as well as the first nonzero power. The absence tests compare two formulas and do not enumerate solutions of the differential equation directly.
