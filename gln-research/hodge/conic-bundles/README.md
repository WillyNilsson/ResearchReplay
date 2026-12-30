# The Brauer group of a conic bundle and the threshold eleven

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](conics.pdf) · [LaTeX source](conics.tex) · [Checks](check_conics.py)

## Proposed result

Let a smooth projective threefold be a flat plane conic bundle with smooth generic conic over a smooth projective rational surface over an algebraically closed field. Count the connected components of the discriminant over which the family of lines is connected. If the count is $r$, the Brauer group is a vector space of dimension $\max(r-1,0)$ over the field of two elements. Its dual is the torsion in the group of curves modulo algebraic equivalence. Actual differences of fiber lines realize the pairing.

A **nonzero** Brauer group already forces $b_2\ge11$. At equality the base has a genus-one pencil, the discriminant is supported on whole fibers with proportional multiplicities and $b_3=0$. The examples have every positive Brauer rank at those same Betti numbers in every characteristic. Each admits a separable rational parametrization of degree two.

The count for complex standard conic bundles is classical. See [Prokhorov, §6](https://arxiv.org/abs/1712.05564v6). The draft includes characteristic two, even a whole divisor of geometric double lines. It also gives an obstruction sequence over arbitrary fields and in arbitrary base dimension. An example in Section 2 shows why the count alone can fail there. Section 6 explains an ambiguity in the product condition of [Ambrosi and Ancona, Definition 5.1(2)](https://arxiv.org/abs/2503.12979v1), with a rational example illustrating why the permutation of the lines matters.

## Review and reproduction

- Sections 2–3 compute relative multidegrees, lift the individual tests by flat Kummer cohomology and lift principal divisors using quaternion norms.
- Section 4 handles multiple discriminant components by differentiating the quadratic form, then uses the surface intersection pairing. The bound concerns the specified conic bundle models.
- Section 5 gives the elliptic pencil, boundary calculations and extension to a smooth projective total space. The proof is independent of the other drafts in this repository.

Run `python3 check_conics.py` with Python 3 and SymPy (tested with 1.14.0). The script checks 143,156 multidegree assignments, 3,198 local contact comparisons, two norm identities, the quadratic tangent calculation and the symbolic Chern class pushforwards. These checks do not verify the cohomology, geometry or general proof. Rebuild with `latexmk -pdf conics.tex`.

This manuscript has not received external peer review. The literature search is incomplete and no priority is claimed.
