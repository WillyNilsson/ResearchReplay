# Local Weil–Deligne representations on a double cover over ℚ

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Paper](suspension.pdf) · [LaTeX source](suspension.tex) · [Finite checks](check_wd.py)

Can globally irreducible cohomology contain prescribed local behavior at several primes? This paper treats the local Weil action, including wild inertia and the full Frobenius operator, together with monodromy $N$. It works with unfiltered data, including at the residue characteristic.

## Proposed results

- **Theorem 1** places the cohomology in every degree of any finite list of smooth projective varieties over finite extensions of $p$-adic fields, allowing different $p$, into one middle degree of a double cover over $\mathbb Q$. The inputs are normalized by explicit unramified characters and induced to the rational local field. The construction gives subquotients in general and direct summands for curves and surfaces. A threefold suffices for curves and a sevenfold for surfaces. One congruence class of covers works for all coefficient primes.
- **Theorem 2** shows that upgrading every such subquotient to a direct summand is equivalent to weight–monodromy. Testing just the Tate eigenvalue at the center in odd middle degree also suffices.
- **Theorem 7** gives a second test on rational varieties over $\mathbb Q$. A single failure would force arbitrarily large pole orders of the local middle Euler factor at its central argument in every sufficiently large odd dimension. A single blowup of projective space with geometric Picard number two suffices. This concerns local polynomials only.
- **Proposition 8** locates the obstruction inside the radical of a symmetric pairing. An explicit example shows why knowing the weight of the boundary source alone is insufficient.
- **Theorem 9** characterizes abstract Frobenius-semisimple local parameters that occur as direct summands after normalization. The conditions are monodromy purity of the specified weight and Frobenius eigenvalues that are units at every finite place away from $p$. The construction uses products of curves, and the ambient Frobenius is left unchanged.
- **Corollary 10** gives one cover for an individual geometric input after Frobenius semisimplification of that input, at every prime where it satisfies weight–monodromy. All monodromy operators are retained.

**The general weight–monodromy conjecture remains an input to the universal splitting statement.** The equivalences, inverse theorem and stated low-dimensional conclusions use classical results. No general arithmetic reciprocity assertion or unverified period-ring identification is assumed. The construction makes no assertion about preserving the Hodge filtration, integral splittings, or canonical splitting maps across primes.

The [algebraic monodromy](../symplectic/) and [adelic image](../adelic/) drafts supply the global conclusions. The [finite-field construction](../realization/) uses a different local chart and has a stronger conclusion for those inputs. These are AI-assisted arguments without external peer review or formal verification. The literature search is incomplete. We make no priority claim.

## Reproduction

Run `latexmk -pdf suspension.tex` and `python3 check_wd.py` with assertions enabled. The script checks 324 extension calculations by integer identities and maximal ranks modulo 1009, 841 central vectors and 32 examples of the hyperbolic reduction. It tests linear algebra in finite examples. It does not check the comparison theorems, the geometry, or the universal quantifiers.
