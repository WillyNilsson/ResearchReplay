# Finite-field cohomology on one double cover over ℚ

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Paper](realize.pdf) · [LaTeX source](realize.tex) · [Exact checks](check_blocks.py)

## What the paper proposes

- **Theorem 1** places the cohomology in every degree of any finite list of smooth projective varieties over finite fields on a single rational double cover. The list may use different characteristics. Each space occurs locally at its own prime, with the original Frobenius recovered by explicit rescaling and cyclic induction. One congruence class of forms suffices. The construction uses the [all-prime monodromy theorem](../symplectic/).
- **Theorem 2** tests finite-field Frobenius semisimplicity at one eigenvalue of squared Frobenius. A single failure would give linearly growing Jordan blocks throughout classes of positive density, even when the global image has full algebraic monodromy. The density is for each fixed dimension and sufficiently large admissible branch degree.
- **Corollary 6** gives a low-degree example. Prescribe an elliptic curve over the prime field at each of finitely many primes. A quartic double solid realizes all those first cohomology spaces locally, with a Tate twist, and has global algebraic monodromy $\operatorname{GSp}_{20}$ at every coefficient prime.

The summands are in the unfiltered local Weil–Deligne representation before any Frobenius semisimplification. This includes the coefficient prime. There is no claim of a filtered splitting, integral splitting, or compatibility of the separate splitting maps across primes. The earlier [product construction](../semisimplicity/) provides explicit semistable models for a different family. Here we only need one smooth affine chart at each prescribed prime.

Both the realization and the equivalence have classical arguments. **Proving semisimplicity by the test still needs an arithmetic input.** See the [companion interface note](../interface/) for a conditional deduction. The present draft has no independent peer review or formal verification. The literature search is incomplete and we make no priority claim.

## Reproduction

Run `latexmk -pdf realize.tex` to build the paper and `python3 check_blocks.py` with SymPy installed for the finite examples. We checked 64 cyclic induction splittings, 90 examples of kernel growth and 56 tensor identities. The script also checks point counts and a simultaneous polynomial residue at 2, 3, 5 and 11. It does not construct an explicit smooth global example or verify a geometric comparison theorem.
