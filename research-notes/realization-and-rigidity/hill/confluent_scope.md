# Inverse monodromy for confluent Heun equations and their degenerations

Willy Nilsson, with substantial AI assistance. Research draft, January 2027. No claim of priority or independent verification.

The [paper](confluent.pdf) has [LaTeX source](confluent.tex). Please read it with *Continuation of Heun accessory parameters*, particularly §§4–5. It applies the continuation argument of that paper and its fixed-resonance theorem. The calculation of the high critical values here is independent. The reference to *A walk sum and an antiperiodic Hill gap* is for comparison only.

## Main claims

- Theorem 1 describes the full permutation group of the inverse sheets with the logarithm of the multiplier continued along closed loops. This addresses the confluent question suggested by [Baerman, Bonori, Ravazzini and Teschner, p. 10](https://arxiv.org/pdf/2612.11899v2#page=10) at any fixed nonzero scale. It also covers the other mass decouplings of [Jeong and Pedroni, §2.3](https://arxiv.org/pdf/2607.24920v2#page=13) as specified in the text.
- Theorem 2 gives the leading displacement of high critical values, including the smaller displacement after one trigonometric factor vanishes. Lemma 3 matches canonical solutions with a fixed choice of logarithmic phase. The estimates use fixed parameters and bounded complex displacements from a large positive half-integer.
- Proposition 4 reduces the possible two-family obstruction to a polynomial test. This uses the small-scale result from the regular companion paper and holomorphic dependence to allow arbitrary fixed nonzero scale.

These are results for the ordinary differential equations. The paper does not continue nonlinear integral-equation contours or prove identities for partition functions.

## Reproducing the checks

~~~sh
pdflatex -halt-on-error confluent.tex
pdflatex -halt-on-error confluent.tex
python3 -B confluent_check.py
python3 -B confluent_numeric.py
~~~

The [symbolic checks](confluent_check.py) use SymPy, tested with 1.14.0. They verify the conic algebra, 76 trigonometric phase cases by Laurent polynomial substitution, and the normal forms and diagonal swap. The [numerical illustration](confluent_numeric.py) uses mpmath, tested with 1.3.0. See the [recorded output](confluent_check.txt).

The numerical test solves a truncated Fourier determinant equation and its derivative in the accessory parameter together, independently of the canonical solutions. It covers both families and all five cases of the phase table, including complex scale at even resonance. Each ratio compares the finite critical displacement to the leading asymptotic term. The reported change compares Fourier tails of lengths 58 and 74. These are point estimates with no interval enclosure. None of the mathematical arguments relies on these checks.

The literature comparison was targeted. It cannot establish historical priority.
