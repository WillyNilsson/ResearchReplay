# A unirational threefold with no self-dual algebraic representative

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Read the paper](nondual.pdf) · [LaTeX source](nondual.tex) · [Exact checks](check_nondual.py)

## What is new in this draft

The [earlier construction](../incidence-kernel/) gives a Jacobian whose prescribed cup polarization fails to be principal. Here the abelian variety has **no isomorphism to its dual**, even if we drop compatibility with cup product or symmetry. This rules out every principal polarization.

The explicit input is the smooth model of

$$y^{229}=\frac{t(t-1)}{t-3}$$

in characteristic 233. Its genus is 228. The associated threefold has an integral universal codimension-two cycle and a purely inseparable parametrization by projective space of degree $233^{19}$. Its incidence kernel has exponent $233^{13}$. The no-isomorphism result persists for every smooth projective threefold in the stable birational class, and even after adjoining any common abelian factor. The proof also gives examples in infinitely many other characteristics.

The same curve equation over the complex numbers gives a separate application. Its Jacobian has a Fourier–Mukai partner with no principal polarization. Thus these abelian varieties have equivalent bounded derived categories of coherent sheaves even though only one can carry a principal polarization.

## How to read the proof

* Section 2 supplies infinitely many parameters by a monodromy argument. Section 3.1 checks the individual parameter 3 directly using Cartier coefficients and a bound on degrees of roots of unity.
* The obstruction is an ideal class of order three in the real quadratic field of discriminant 229. Section 3.2 computes incompatible valuations for a hypothetical determinant. The argument allows arbitrary common factors.
* Section 4 compares the incidence kernels as group schemes under stable birationality. Section 5 uses the [higher-power computation](../higher-kernel/) to identify the quotient as the actual algebraic representative.
* Section 6 lifts the curve and the quotient. The complex assertion only needs the curve, the abelian variety and the symplectic criterion for derived equivalence. It is independent of the threefold calculation.

The examples do not settle the separably rationally connected case. No priority claim, external referee report or formal verification is implied.

## Replay

From this directory with Python 3.9 or later and TeX Live, run

~~~sh
python3 check_nondual.py
latexmk -pdf -interaction=nonstopmode -halt-on-error nondual.tex
~~~

The script uses two independent calculations for each of the 228 Cartier coefficients at the explicit parameter. It checks the orbit table, 114 inertia trace classes, the quadratic norms and the valuations 2,128 and 2,888. It does not construct the infinite sequence of Chebotarev points or certify the geometric assertions.
