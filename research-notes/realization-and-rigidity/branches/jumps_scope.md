# Rigidity from one elliptic period

Willy Nilsson with substantial AI assistance. Research draft for review. No priority claim or independent verification.

The main theorem compares a **single** nonzero period from each of two elliptic equations with four half-period translates of the Weierstrass function. At least the first period must have a divergent expansion at large energy. A convergent expansion would be invisible to this test. The lattices and cycles may be different, and the comparison can use an unknown formal change of energy, a multiplier and an additive error. All three are required to have tail Borel transforms regular on finite segments outside finitely many rays.

Under these hypotheses the multiplier must be rational and constant, the energy change must be affine in squared energy, and all periods agree in rescaled coordinates. This is rigidity of the formal period map, allowing isospectral presentations. The proof uses the companion **Energy rigidity for two elliptic periods**, including its strip lemma and Theorem 1.

## Proof structure

- Theorem 2 gives the pole and logarithm at any fixed distance along a lattice ray, also when the parameters move.
- Propositions 3 and 4 give finite Laplace displacement and inversion formulas with endpoint estimates. No assumption of infinite-ray summability in irrational directions enters.
- Section 8 compares the first active points on opposite rays. This forces the multiplier to be constant. The same matching on two independent rays recovers the full period maps.
- Section 9 extracts coefficient asymptotics directly from the singularities, retaining the possibility of cancellation between equally near points.

## Reproduction

Typeset `jumps.tex` three times with pdfLaTeX. Run `python3 jumps_check.py` with SymPy for the conic, initial logarithmic coefficients and a folded presentation. Run `python3 jumps_numeric.py` with mpmath to compute the Riccati recursion through order 113 for a square lattice and compare the results with formula (16).

In the numerical example the polynomial reduction uses $(\wp')^2=4\wp^3-4\wp$. For $I_j=\int_T\wp^j$ the derivative of $\wp^{j-2}\wp'$ gives $(2j-1)I_j=(2j-3)I_{j-2}$. These steps use exact rational arithmetic. The last substitution of elliptic integrals and the logarithmic corrections is numerical. The files with suffix `_check.txt` and `_numeric.txt` are saved outputs. The numerical estimates carry no interval guarantee.
