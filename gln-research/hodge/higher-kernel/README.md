# Unbounded incidence exponents on unirational threefolds

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Read the paper](higher.pdf) · [LaTeX source](higher.tex) · [Exact checks](check_higher.py) · [First paper on the construction](../incidence-kernel/)

## Main result proposed for review

Fix an algebraically closed field of characteristic $p>0$. For every $q=p^n>1$ there is a smooth projective threefold $X$ on which the following integers all equal $q$.

* The exponent of the kernel of the polarization prescribed by cup product
* The exponent of the group of algebraically trivial codimension-two cycles killed by every correspondence to divisors
* The least integer killing degree-zero zero-cycles over every field extension
* The least degree of a parametrization by a ruled threefold, including after taking products with projective space

A purely inseparable parametrization from projective space realizes that degree. The threefold has an integral universal codimension-two cycle. Its dimension and characteristic stay fixed while the dimension of the associated abelian variety grows.

## What changes at higher powers

The original curve Jacobian can map to the algebraic representative with nontrivial kernel. Theorem 2 computes both this kernel and the polarization kernel for all cyclic orders $m\ge3$ dividing $q+1$. The key steps for independent review are the integral curve lattices in §3, the inverse Frobenius calculation in §4 and the simultaneous treatment of the étale and connected kernels in §5. Section 7 also constructs a symplectic isomorphism of the two products with their duals and applies the Fourier–Mukai criterion.

The paper uses the [first draft at commit 7179e89](https://github.com/WillyNilsson/ResearchReplay/tree/7179e8976b8ac2d61fd91d4809472b10dce03160/gln-research/hodge/incidence-kernel) for the resolution, logarithmic product detector and stable birational obstruction. No priority claim, external referee report or formal verification is implied.

## Replay

From this directory with Python 3.9 or later and TeX Live, run

~~~sh
python3 check_higher.py
latexmk -pdf -interaction=nonstopmode -halt-on-error higher.tex
~~~

The script checks 272,398 character lines in 28,749 orbits, with 966 degree comparisons, 55 extremal cases counted with repetitions and two explicit examples. It checks finite arithmetic. The statements about Chow groups, integral cohomology and derived categories require the proofs.
