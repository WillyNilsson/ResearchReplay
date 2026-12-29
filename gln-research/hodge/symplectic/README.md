# Full symplectic monodromy at every coefficient prime

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Six-page paper](symplectic.pdf) · [LaTeX source](symplectic.tex) · [Integer checks](check_chain.py)

For double covers of projective space the draft gives a single congruence condition on the branch polynomial ensuring full algebraic monodromy on middle cohomology for every coefficient prime. The modulus may avoid any fixed finite list of primes. Thus one can impose separate local conditions at those primes. The result concerns the Zariski closure of the actual image. Integral and residual surjectivity are outside its scope.

In dimension $m=2^h-1$ with $h\ge 2$, the branch degree is $r+1$ for an odd prime $r$ satisfying $r^2\equiv 1\bmod 2^{h-1}$. In dimensions 3, 7 and 15 every odd prime works. The argument combines tame actions of a chain form and a cyclic form with finite Hilbert specialization. Proposition 5 isolates the comparison across primes.

No conjectural arithmetic input or external Lean development is used here. The proofs are written mathematics. We make no priority claim. Prior-work checks are incomplete and this draft has no independent peer review.

## Reproduction

Run `python3 check_chain.py` with the standard library. The script checks the integer formulas in 172 admissible pairs with $3\le r\le201$ and $2\le h\le8$. It performs 3,884 trace comparisons and counts the subsets of orbit sizes satisfying the divisibility condition by keeping exact multiplicities modulo the indicated power of two. It checks no geometric or Galois-theoretic input.

Run `latexmk -pdf symplectic.tex` with a standard TeX Live installation to build the paper.
