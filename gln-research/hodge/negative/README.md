# Negative algebraic K-theory with rapidly decaying coefficients on smooth projective varieties

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](negative.pdf) · [LaTeX source](negative.tex) · [Finite checks](checks.py)

Build with `latexmk -pdf -interaction=nonstopmode negative.tex`. The sources are negative.tex, realization.tex, cuts.tex, pairing.tex, vanishing.tex, low.tex, flat.tex, lower.tex, generic.tex and refs.tex.

Let J be a two-sided operator ideal among the compact operators. The realization in degree −m takes values in rational cohomology in degrees of the parity of m. Write D(a) for the diagonal with entries exp(−j^(1/a)) and D* for the diagonal with entries j^(−1/2).

- On every abelian variety A and for m = 1, 2 or 3, the component in cohomology degree m vanishes if D(m/2) is absent from J. If D(m/2) belongs to J, the image contains all of H^m(A) for every m ≥ 1.
- Outside countably many proper closed analytic subsets of the marked period domain, the same threshold gives a dichotomy on *all powers* for m = 1, 2 or 3 when D* is absent. Below threshold the entire image vanishes. At and above threshold the image consists of all rational classes of the right parity whose Hodge components satisfy |p−q| ≤ m. The second assertion works for every m ≥ 1.
- An orthogonality theorem pairs the realizations in degree −m and −n against every ordinary algebraic correspondence on two smooth projective varieties. It applies for m+n = 2r > 0 when the respective singular values decay faster than every exp(−L j^(1/a)) and exp(−L j^(1/b)) with a+b ≤ r for r ≤ 3, or a+b ≤ 2 for r ≥ 4. In particular with faster-than-exponential decay and m ≥ 2, no nonzero Hodge class occurs as a homogeneous component on an abelian variety. On a CM abelian variety the entire realization vanishes for these m.

The [decay results, v2](https://github.com/WillyNilsson/ResearchReplay/tree/25f8b48f1c3ae6b60993d261d5e9037d7cb5163b/gln-research/hodge/decay) supply point obstructions, the low-degree bound (Corollary 33), the estimates for flat tubes, and the Toeplitz construction. The comparison extends the [rapid matrix draft](https://github.com/WillyNilsson/ResearchReplay/tree/fd7d9505bfdda3540956da71baa7674e631c1843/gln-research/hodge/rapid-matrices) to Laurent parameters and finite-section traces.

No claim of priority. It does not answer the removal-of-coefficients problem in degree zero. Independent review, especially of the trace comparison, anisotropic estimates and tensor product compatibility, is needed before relying on the result.

## Finite checks

Run `python3 checks.py` with the standard library. The script stacks all symplectic contractions with tensor powers of quotient maps by selected Lagrangian subspaces. In 13 cases the combined integral matrix has full column rank modulo 101, proving a zero common kernel over the rationals for those examples. This checks a finite part of the linear algebra in the last section. It does not certify the estimates, K-theory or general theorem.
