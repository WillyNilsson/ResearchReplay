# Quadratic twists over number fields

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Manuscript](twists.pdf) · [LaTeX source](twists.tex)

Fix an elliptic curve over a number field. How often do its quadratic twists acquire multiple independent points? Goldfeld asked the original question over the rationals. A number field can change even the predicted proportions of ranks zero and one.

## What the paper proposes

- **Theorem 1** gives a density-one result over every fixed number field, for every fixed elliptic curve. The two-primary Selmer corank takes the smallest value allowed by its parity, either zero or one. The local parity weights determine the limiting distribution and every fixed exponential moment. We order twists by relative discriminant norm and allow finitely many local prescriptions.
- **Corollary 2** bounds the density of twists of Mordell–Weil rank at least two by zero. The full rank law uses finiteness of the two-primary Tate–Shafarevich groups. An analytic rank law further needs analytic continuation and rank equality. These are separate hypotheses in the paper. We have not verified the recent OpenAI preprint claiming them.
- **Theorem 17** studies the final quadratic step of extensions whose normal closures have two-group Galois group. Its limiting weights account for the field below that step. This includes dihedral quartic fields.
- **Corollaries 18 and 19** give rigidity for complex multiplication and a density-zero statement for the congruent number equation with Gaussian integer areas. The latter says nothing about the density among ordinary positive integer areas.

The new argument proposed here matches residual cocycles on several twists and divides their differences by two on a product. Repeating this restores information lost by an alternating pairing on the original two-torsion. The hardest steps to check are the prime selection and pairing test in Sections 3–4, keeping all lower coordinates in the successive comparisons, and the final lattices in Sections 9–10.

## Earlier work and status

[Smith](https://arxiv.org/abs/2503.17619) covers the rational base field and discusses the obstacles to extension in Remark 1.19. We use results from his [distribution papers](https://arxiv.org/abs/2207.05143) and adapt a lifting argument of [Martin](https://hexagonmath.org/abs/2612.05682v2). The parity law comes from [Klagsbrun, Mazur and Rubin](https://arxiv.org/abs/1111.2321v4). Section 1 checks the starting parity in their Example 7.13 and distinguishes the different orderings.

This is a proposed proof with internal AI-assisted review. It has no external peer review or formal verification. The literature search is incomplete and we make no priority claim.

## Reproduction

Use LaTeX with `latexmk` and Python 3 with NumPy. Keep assertions enabled.

```sh
latexmk -pdf twists.tex
python3 check_gaussian.py
python3 check_lifting.py
python3 check_rows.py
python3 check_cm.py
```

The scripts check the example, finite pairing identities, small affine and regular modules, and local lattices modulo four. They do not verify the cohomological comparisons, character sums, asymptotic estimates or global conclusions.
