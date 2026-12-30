# Exponential growth of integral Hodge defects on powers of a threefold

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](defects.pdf) · [LaTeX source](defects.tex) · [Checks](check_defects.py)

## Proposed result

A fixed integral cohomology class $z$ on a threefold can require a multiplier of $n$ to be algebraic, while the external product of $m$ copies of $z$ requires **exactly $n^m$**, even allowing arbitrary algebraic cycles on the product. This happens for every $m$ simultaneously. For example, take $n=6$. The classes on the first four powers need multipliers $6,36,216,1296$.

The paper constructs a smooth projective simply connected threefold $Y_n$ for every positive $n$ congruent to 0 or 1 modulo 6. The orders can therefore be arbitrarily divisible. The varieties have number-field models and the same rational Chow ring with degree map as the rational example $Y_1$. All have free integral cohomology with Betti numbers $(1,0,43,0,43,0,1)$, and all their integral cycle maps are injective. For $n>1$ their Kodaira dimension is one.

- On $Y_n$ the degree-four integral Hodge defect is $(\mathbb Z/n)^2$. The Brauer group vanishes and the third unramified cohomology group with $\mathbb Q/\mathbb Z(2)$ coefficients is $(\mathbb Z/n)^2$.
- On $Y_n^m$ the exponent in codimension $c$ is $n^{\min(\lfloor c/2\rfloor,3m-c)}$. Theorem 2 gives the formula for mixed products. Section 8.1 also determines the two largest layers of elementary divisors in degree $4m$ away from 2 and 3.
- On $Y_n^m$ the generic point modulo a constant point still has order $n$. The least multiplier making the **entire diagonal** a sum of exterior products is $n^m$.

These examples address [Diaz’s question](https://arxiv.org/abs/2204.13818v1) with torsion-free cohomology and give sharpness on every power of a fixed complex variety for the exponential upper bound in [Ercan’s Theorem A](https://hexagonmath.org/abs/2612.08338v1). See also [Ercan’s mixed products](https://hexagonmath.org/abs/2612.11131v1). The finite groups in the [companion construction](../torsion-threefolds/) for odd orders come from torsion cohomology.

## Where to check the proof

The lower bound has to control cycles that mix different factors. Section 4 excludes certain products of Frobenius eigenvalues by conjugating every factor at once. Section 5 specializes the same elliptic curve in every slot to a polygon, using the primes 7 and 13 separately. Section 7 checks the double-cover descent integrally. Section 10 treats the closed fibers in the diagonal argument.

Run `python3 check_defects.py` with Python 3.10+ and SymPy (tested with 1.14.0). The script checks the explicit equations, the pencil lattice, both sign calculations, 119,400 character lines for orders through 600, 7,782 Frobenius orbits and 21,844 degree choices for mixed products. These are finite consistency tests. They do not prove the geometric, arithmetic or motivic claims. Rebuild with `latexmk -pdf defects.tex`.

The paper uses classical comparison and cycle theorems cited in the text. It gives exponents in all codimensions, with more detailed group computations in selected degrees. It does not claim a complete list of elementary divisors in all degrees. The literature search is incomplete. No priority claim or external peer review is implied.
