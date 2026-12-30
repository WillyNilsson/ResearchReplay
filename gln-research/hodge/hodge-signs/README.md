# The Hodge standard sign from ordinary hard Lefschetz

**Willy Nilsson** · Research draft developed with substantial AI assistance · 30 December 2026

[Paper](signs.pdf) · [LaTeX](signs.tex) · [Exact finite checks](check_signs.py)

The main question is a sign in an intersection number. On a smooth projective $n$-fold let $x$ be a rational cycle of codimension $i$ with $2i\le n$, and let $L$ be ample. Suppose $L^{n-2i+1}x=0$ in a Weil cohomology with hard Lefschetz, for example geometric $\ell$-adic cohomology. Theorem 1 proposes

$$
(-1)^i\int_X x^2L^{n-2i}\ge 0,
$$

with equality precisely when $x$ is **numerically trivial**. The ground field may be algebraically closed of any characteristic.

A wrong sign gives a two-dimensional operator whose eigenvalues square to a negative rational. Arranging copies of it around a cycle of projective lines forces exact cancellation in a top Chern class calculation. Two rational parameters let the cancellation persist when every bundle is made ample. Ordinary hard Lefschetz on a projective bundle then gives a contradiction. An alternating tensor identifies the whole radical.

## What this would give

* The numerical Hodge standard conjecture under the Lefschetz standard conjecture on algebraic classes. Examples include all abelian varieties and finite products of varieties satisfying $B$. The proof uses classical results and is independent of recent work on the Hodge conjecture for CM abelian varieties. See also [Milne's report](https://hexagonmath.org/2611.00244) for stronger results on abelian varieties by another route.
* Under $D$ in the given cohomology, the homological Hodge standard conjecture. With the [December 2026 preprint on divisors](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) as a separate input, the numerical result in codimension two for all varieties in positive characteristic, hence all required degrees through dimension five.
* Universal numerical hard Lefschetz and universal numerical Hodge–Riemann are equivalent. With algebraic degree projectors on $X$, algebraicity of all Lefschetz inverses on $X$ is equivalent to the absence of a nonzero isotropic rational class in one numerical primitive space on $X^2$. The degree projectors are known for geometric $\ell$-adic cohomology over the algebraic closure of a finite field.
* An affirmative answer to the **signed primitive incidence question** of [Grothendieck's 1964 programme](https://grothendieck.umontpellier.fr/44.pdf) in the formulation of [Hexagon 2612.02991, §2](https://hexagonmath.org/2612.02991). For every family over an abelian variety whose mixed component is primitive, its signed incidence divisor is ample on the quotient by its connected radical. The assertion for a prescribed summand uses the algebraic orthogonal projector required in that formulation.

## Boundaries and verification

Primitivity in numerical classes may be weaker than primitivity in cohomology. Also, a numerically trivial class might be nonzero in cohomology. The draft identifies each gap explicitly. It does **not** prove $B$ or $D$ in general, assert the existence of all primitive projectors, or give an unconditional proof of all the standard conjectures. No part requires a higher-rank automorphy formalization.

Run `python3 check_signs.py` with Python 3.10 or later. A two-state transfer matrix computes the full coefficient after adding a common perturbation to the twists. It checks 18 cycles over six imaginary quadratic fields, 2,502 affine coefficient identities and 36 exact positive corrections. The script also checks 891 alternating tensor identities and 21,844 exterior basis cases. The tests use artificial inputs to polynomial identities. They cannot establish the algebro-geometric steps or replace external review.

This is a proposal for expert scrutiny. Internal AI-assisted adversarial checks have been performed. There is no claim of peer review, formal verification or priority.
