# Height spectra of elliptic curves and isogenies up to quadratic twist

[Paper](spectra.pdf) · [LaTeX source](spectra.tex) · [Exact algebra checks](check_conics.py)

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, external peer review or formal verification.

Suppose we keep just the positive Néron–Tate heights of rational points on all quadratic twists of an elliptic curve over the rationals. We discard the points, the twists and even the number of times each height appears.

**Theorem 1 says this set of real numbers determines the elliptic curve up to quadratic twist.** More generally, suppose a positive proportion along some sequence of cutoffs of the heights from F occur after multiplication by a fixed positive real number m in the set for E. Then m is an integer and there is a rational isogeny of degree m from F to a quadratic twist of E. Conversely such a map accounts for every scaled height.

## Other results in the paper

- For any finite family of positively scaled sets, Theorem 2 gives the exponential rate of their intersection from the least common weighted degree of rational isogenies from a single curve to twists of the given curves. It includes a main term with a smaller exponential error. If there are no such maps, the count is at most polynomial in the logarithmic height cutoff.
- Theorem 3 describes the multiplicity when counting rational x-coordinates. There is one extra family of systematic coincidences at j = 287496. Section 6 gives four conics and a concrete example. On the curve `y² = x³ − 6x² + x` the coordinates 4, 1/4, 9 and 1/9 give the same positive height across twists.
- Sections 3 and 4 treat exact coincidences on arbitrary real algebraic curves and give a bound for polynomial relations in any fixed number of heights. For example, each fixed sum or product of k positive heights up to T has at most polynomially many representations in T, uniformly in the chosen number, for fixed k and curves.

## Dependencies and scope

The main arguments combine the published [Binyamini–Novikov–Zak counting theorem](https://doi.org/10.4007/annals.2024.199.2.5), analytic continuation of elliptic functions, classical height theory and arithmetic geometry. Section 7 explains a separate implication of [He and Jian’s recent preprint](https://hexagonmath.org/abs/2612.08412v1) and the distinction between real and rational scales. Its period-theoretic inputs are unnecessary for the main results.

The bounds allow exceptional coincidences. They do not give an algorithm for exact comparison of arbitrary real heights or an efficient way to recover a curve from rounded samples. The twists range over both signs. The arguments use the absolute height of the divisor of the origin.

Run `python3 check_conics.py` with SymPy installed to verify the two isogeny formulas, the conic parametrizations, the discriminant identities and the four-coordinate example. These are symbolic checks of the explicit algebra. The counting and rigidity proofs are in the paper. Build with `latexmk -pdf spectra.tex`.
