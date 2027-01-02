# Continuation of Heun accessory parameters

Willy Nilsson, with substantial AI assistance. Research draft, January 2027. No claim of priority or independent verification.

The [paper](sheets.pdf) and [LaTeX source](sheets.tex) stand alone. The mathematical inputs beyond standard complex analysis, elliptic functions and linear ODEs are the classical Fricke relation and Takemura’s trace symmetry. The symmetry enters §§6 and 7.

## Reading the results

- Theorem 1 describes the full permutation group of the inverse sheets as the logarithmic eigenvalue moves around **closed loops in its own complex plane**. This addresses the regular Heun question suggested by [Baerman, Bonori, Ravazzini and Teschner, p. 10](https://arxiv.org/pdf/2612.11899v2#page=10). Theorem 1 assumes at least one open parity. The proof uses no assertion about continuing a nonlinear integral equation or about the quantum origin of a classical action.
- Proposition 2 computes the exponentially small displacements of the high critical values at fixed modulus. It distinguishes a nonzero leading term, a delayed splitting and exact closure.
- Theorem 3 gives fixed-resonance spectral criteria for regular Heun and the mass decouplings specified in §5. Compare [Jeong and Pedroni, §3.3](https://arxiv.org/pdf/2607.24920v2#page=27), especially (3.78) and (3.83). The order of quantifiers is fixed masses and index, then sufficiently small nonzero cross-ratio. The proof does not establish identities for an instanton series.
- Theorem 4 reduces the square obstruction to two polynomials at any fixed modulus in a closed parity. It applies also when both parities are closed.

- Theorem 5 handles simultaneous closure of both parities near the cusp and off a discrete set of moduli. It identifies the trivial group of the free case. The paper leaves the group at a possible exceptional modulus for separate analysis.

## Reproducing the checks

~~~sh
pdflatex -halt-on-error sheets.tex
pdflatex -halt-on-error sheets.tex
python3 -B sheets_check.py
python3 -B sheets_numeric.py
~~~

The [exact checks](sheets_check.py) use the Python standard library. The [numerical illustration](sheets_numeric.py) uses mpmath, tested with 1.3.0. See the [recorded output](sheets_check.txt).

The exact checks test the conic algebra at 500 rational inputs. They compute diagonal Schur roots from continued fractions for 240 parameter choices covering all nine decouplings and indices 1 through 6. They also compare the limiting Frobenius products by exact polynomial interpolation.

The numerical illustration computes a critical multiplier by simultaneously solving a finite Fourier determinant equation and its derivative in the accessory parameter. The ratio is the observed critical displacement divided by the leading prediction of Proposition 2 at cross-ratio 0.04. It should tend to one. The two examples use powers 1 and 2 of the exponential scale. The displayed change compares truncations with 78 and 94 additional indices on each side. The computations use 205 decimal digits internally because the displacements can be much smaller than ordinary floating-point rounding error. These are exploratory point estimates with no interval enclosure. None of the finite checks proves the analytic continuation, estimates at infinity or group theorem.

The bibliography records a targeted primary-source comparison. It cannot establish historical priority.
