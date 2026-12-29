# Maximal adelic images for double covers of projective space

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Paper](images.pdf) · [LaTeX source](images.tex) · [Exact checks](check_images.py)

## Proposed theorems

The question is which simultaneous integral symmetries can occur on middle cohomology under the absolute Galois group of the rational numbers. The groups below use the Tate twist $(m-1)/2$ in odd dimension $m$, so the multiplier is the inverse cyclotomic character.

| Family | Proposed image | Range of the conclusion |
| --- | --- | --- |
| Sextic double solids | Full $\operatorname{GSp}_{104}(\widehat{\mathbf Z})$ | Density one in integral coefficient boxes |
| Quartic double solids | The subgroup of $\operatorname{GSp}_{20}(\widehat{\mathbf Z})$ preserving the mod-2 quadratic form and satisfying the explicit discriminant character relation | Density one in integral coefficient boxes |
| Dimensions $2^h-1$, degrees $r+1$ as in (1) | Full image if $r\equiv1\bmod4$, with the analogous quadratic and character restrictions if $r\equiv3\bmod4$ | Relative density one within each of the two-prime congruence classes (2)–(3) |

In the first two cases the claimed exceptional proportion is $O_A((\log H)^{-A})$ for each fixed $A>0$, by the specialization theorem for families of principally polarized abelian varieties of [Landesman, Swaminathan, Tao and Xu](https://arxiv.org/abs/1608.05371v3). The higher-dimensional argument uses tame inertia, the geometry of the discriminant and a fourth-moment calculation.

**Theorem 3** gives the joint image for independent choices, even in repeated families. Over the maximal abelian extension of the rationals the prescribed derived groups occur as a direct product. **Corollary 11** combines this with the [local realization construction](../realization/). The [earlier algebraic monodromy result](../symplectic/) controls every member of an appropriate progression. In general the exact adelic conclusion here concerns almost every member.

These are written arguments using classical inputs. No conjectural arithmetic comparison or external Lean development is used. We make no priority claim. Prior-work checks are incomplete and this AI-assisted draft has no external peer review.

## Reproduction

Run `latexmk -pdf images.tex` to build the paper. Run `python3 check_images.py` using the standard library to check the six-dimensional vanishing-cycle configuration, ten binary span calculations, the explicit sextic residues, and all 91,390 four-point sets in projective three-space over the field of three elements. These tests check finite examples. They do not determine the Galois image of any single form or establish a density assertion.
