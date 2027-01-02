# Elliptic periods and inverse Heun branches

**Willy Nilsson** · Research drafts with substantial AI assistance from ChatGPT and Codex · January 2027

[Research index](../README.md) · [Earlier period calculation](https://github.com/WillyNilsson/ResearchReplay/blob/3beaf46450bf5c3a3727143742b35356a6bc581e/research-notes/realization-and-rigidity/periods/rigidity.pdf) · [Gamma rank calculation](https://github.com/WillyNilsson/ResearchReplay/blob/225b3242360450852f1b60b894ab158e082c2bb8/research-notes/realization-and-rigidity/gamma/gamma.pdf)

## Rigidity from one elliptic period

[PDF](jumps.pdf) · [LaTeX](jumps.tex) · [Scope and proof guide](jumps_scope.md)

A single divergent high-energy period determines the entire period map, up to a rescaling and translation of energy, even with unknown lattices and a specified class of errors. The key distinction is between the Borel transform of a transverse period and one parallel to the test ray. Theorem 2 gives the singular parts at any fixed distance. Propositions 3 and 4 carry the jump through reversion at a finite endpoint. Isospectral presentations can still occur.

[Conic and character checks](jumps_check.py) · [Output](jumps_check.txt) · [Riccati recursion through order 113](jumps_numeric.py) · [Output](jumps_numeric.txt)

## Differential independence of inverse Heun branches

[PDF](branches.pdf) · [LaTeX](branches.tex) · [Scope and proof guide](branches_scope.md)

Theorem A gives joint differential independence for distinct inverse germs of one divergent equation, even for different sheets over the same multiplier. It allows algebraic substitutions of the exponent, all modulus derivatives and specified coupling directions. The coefficient field can include gamma functions of algebraic arguments and their derivatives. Theorem B treats different equations and characterizes dependence of two divergent inverse energies by an affine identity with constant coefficients.

The argument separates individual jumps despite shared exponential scales. The moduli and couplings are fixed after taking the indicated derivatives. The result concerns functions and gives no arithmetic conclusion about their values at a numerical point.

[Bracket, conic, rank and slope checks](branches_check.py) · [Output](branches_check.txt)

Each source builds with three runs of pdfLaTeX. The scripts use Python 3, SymPy and mpmath. Their transcripts are finite checks. No external verification or priority is claimed.
