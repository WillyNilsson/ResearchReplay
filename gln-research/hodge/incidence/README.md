# Integral incidence and canonical polarizations on threefolds

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](incidence.pdf) · [LaTeX source](incidence.tex) · [Exact checks](check_incidence.py)

The [counterexamples](../incidence-kernel/) show how the prescribed polarization can fail to be principal. This paper asks what can always be recovered, and how the failure is bounded.

## Results proposed for review

* Pairings into divisors descend integrally to algebraic representatives in arbitrary codimensions whenever the representatives exist. Universality gives divisibility of the kernel on points and a separate lifting property for purely inseparable isogenies.
* For smooth projective threefolds with zero-cycles universally supported on a surface rationally, the algebraic representative captures the full torsion in the algebraically trivial group, at every prime. Its canonical symmetric isogeny has degree a power of the characteristic in positive characteristic. Its class is ample exactly when the first Betti number vanishes.
* For universally trivial rational zero-cycles, the canonical polarization is principal if the order of the diagonal decomposition is invertible. Every order $N$ kills its entire kernel as a group scheme. A correspondence already induces $N$ times the universal regular homomorphism. The examples in the [first](../incidence-kernel/) and [higher-power](../higher-kernel/) papers give sharp bounds.
* Section 7 gives a criterion on third cohomology alone. For instance equality of the third Betti number with twice the dimension of the representative suffices for the torsion and isogeny assertions. We draw no conclusion about injectivity on the entire Chow group from a cohomological decomposition.

## Conventions and inputs

The class $\theta$ is specified by the condition that $c_1(-\theta)$ be the cup pairing, as in [Benoist–Wittenberg, Property 2.4](https://doi.org/10.14231/AG-2020-025). Section 4 checks the sign against a curve Jacobian. Our comparison with [Achter, Casalaina-Martin and Vial](https://arxiv.org/abs/2007.07470v2) concerns that arXiv version, in particular Question 1.7, Conjecture 5.1, Theorems 12.6 and 12.12, and Question 13.4. The example in Section 3 explains why the divisibility statement for arbitrary surjections needs care at the characteristic prime.

The positive direction for general threefolds uses the middle-degree sign in dimension four from the [Hodge sign draft](../hodge-signs/). The uniruled case has a separate proof using a resolution of the ruling and curve polarizations. The results about inducing maps by cycles are geometric. The polarization descends as a homomorphism over a perfect ground field.

## Verification

Run `python3 check_incidence.py` with Python 3.9 or later and `latexmk -pdf incidence.tex` to rebuild. The script tests 4,675 pairs of finite images, 134,784 lattice factorizations and 4,675 primitive pairings. It tests linear identities and examples. It does not check nonreduced group schemes, geometric realizability or the proofs. No external peer review or priority claim.
