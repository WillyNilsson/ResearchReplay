# One integral Chow ring and unbounded integral Hodge defects

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](torsion.pdf) · [LaTeX source](torsion.tex) · [Checks](check_torsion.py)

## Proposed result

A rational threefold and infinitely many simply connected threefolds have **the same graded integral Chow ring with degree map**. Divisors generate the whole ring. Their integral algebraic cobordism rings and filtered Grothendieck rings with exterior powers also agree. The identifications intertwine every operation natural under pullback between these theories and their stated changes of coefficients, including nonlinear operations in several variables. Yet every odd prime occurs in the failure of the integral Hodge conjecture, even with second Betti number 43 and third Betti number zero. All the examples admit models over number fields.

For every odd $n$, the genus-one construction has the following properties.

- The integral Hodge defect, the Brauer group and the torsion in degree four each have group $(\mathbb Z/n)^2$. Every integral cycle map is injective. The whole defect here comes from torsion.
- The integral Chow motive is the sum of the same Tate part and a self-transpose summand of order $n$ whose Chow groups vanish after every algebraically closed extension. That summand is zero for $n=1$, the rational example.
- The order of the generic point modulo a constant point is exactly $n$. Every positive algebraic $K$-group gains a finite summand $(\mathbb Z/n)^2$ over the contributions from points. Products between the new degree-one and degree-two summands realize the perfect torsion linking pairing, with values in the torsion of $K_3(\mathbb C)$ times the point class.

The paper treats every $n$ and genus $g$ for the cohomology and cycle calculation. Its total defect is $V=(\mathbb Z/n)^{2g}$, with quotient $V/2V$ after removing cohomological torsion. For a separate construction where all the defect survives this removal see the [companion paper](../chow-trivial/). The ring comparison here concerns odd $n$. It does not identify ample cones, pushforwards to the point in all theories, or specified Chern classes.

## Review and reproduction

Section 3 proves a nodal reduction test allowing arbitrary ramification in the fields defining correspondences. The elliptic curve $y^2+y=x^3+2x$ works for all orders at once. Section 5 computes the image of torsion by linking duality. Section 6 checks the full divisor lattice, including the eight stabilizer signs. Section 7 deals with a possible residual projector at the prime two by descent on the generic surface. Section 8 applies finite-coefficient comparison in algebraic $K$-theory.

Run `python3 check_torsion.py` with Python 3 and SymPy (tested with 1.14.0). It verifies the elliptic calculations, 105,876 peripheral tuples, both lattice gluings for all 128 odd orders through 255 and the full rank 43 of the genus-one cubic polarization modulo two. This is a finite consistency check. It cannot certify the geometric, arithmetic, motivic or comparison arguments. Rebuild with `latexmk -pdf torsion.tex`.

The paper cites related work of Benoist–Ottem, Shen, Ercan and Huryn–Newman. The literature search is incomplete. The paper has not received external peer review and no priority is claimed.
