# Positive algebraic K-theory of operator ideals and the Hodge level of projective realizations

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](thresholds.pdf) · [LaTeX source](thresholds.tex) · [Finite checks](checks.py)

## The proposed cutoff

For an operator ideal J contained in the compact operators K, does the map from the positive algebraic group K₂ₖ(J) to K₂ₖ(K) = ℤ hit a generator?

Theorem 1 proposes a single test for every k ≥ 1. The map is split surjective if J contains the diagonal with entries j^(−1/(3k−1)), and zero otherwise. The result concerns the image. We do not compute the kernel.

| Degree | Ordinary Schatten p | Weak Schatten p |
| --- | --- | --- |
| 2 | p > 2 | p ≥ 2 |
| 4 | p > 5 | p ≥ 5 |
| 6 | p > 8 | p ≥ 8 |
| 8 | p > 11 | p ≥ 11 |

Cortiñas and Thom [give an exact sequence](https://arxiv.org/abs/math/0607222v5) for sub-harmonic ideals, including the obstruction in cyclic homology, results in degree two and vanishing for Schatten p ≤ 2k−1. Wodzicki's [relative calculations](https://www.numdam.org/item/AST_1994__226__193_0/) use the ambient ring of bounded operators. Passing to the ideal itself requires care because excision can fail. The present draft gives arguments for both the ordinary nonunital group and the split fibre over the complex numbers. No priority claim.

## Geometric consequences

- Theorem 11 gives an integral lifting range from homotopy K-theory for any smooth projective complex variety.
- Theorem 18 bounds the difference of the Hodge indices of each realized class in every algebraic degree. It uses finite matrix compressions to build a cyclic functional on a finitely generated coefficient algebra.
- Theorem 3 gives the precise image on all powers of an abelian variety at general marked periods for ideals containing the weak Schatten 2 ideal. The exceptional set is a countable union of proper closed analytic loci. On every abelian variety the construction realizes pure classes in the stated degree range.

These statements use the [negative-degree paper](../negative/), especially its comparison for Laurent products, its construction using the Poincaré line bundle and its harmonic tensor argument. This is a result about operator coefficients. The ordinary Hodge conjecture remains open.

## Verification

Run `latexmk -pdf -interaction=nonstopmode thresholds.tex` and `python3 checks.py` from this directory. The script uses the Python standard library. In the example of a polynomial ring with ideal (t^d), it checks the first-slot Hochschild comparison and the filtered cyclic quotient separately in 52 finite cases each. It verifies the squared differential over the integers and exactness in the tested degrees by rank over the field of 101 elements. It also checks the binary shift identity with the necessary leaf correction for finite trees of depths 1 through 12.

The tests cover finite models. They do not check the infinite operator arguments, the K-theory or any geometric application. The manuscript needs independent expert review.
