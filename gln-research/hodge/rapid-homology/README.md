# Absolute Hochschild homology of rapid operators and a bound on the loss of decay

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Paper](point-paper.pdf) · [LaTeX source](point-paper.tex)

Build `point-paper.tex` with `latexmk -pdf -interaction=nonstopmode point-paper.tex`. The inputs are hh-preamble.tex, intro.tex, cells.tex, digits.tex, point.tex, quantitative.tex, coefficients.tex and hhone.tex. Run `python3 checks.py` for arithmetic checks of the shift identities and growth recursion.

Use algebraic Hochschild homology over the rationals. For r>0 let J(r) be either matrices with entries bounded by C exp(−c(1+i+j)^(1/r)) or the operator ideal with the corresponding singular-value bound. Constants may depend on the element.

- For each n>0, the map on degree-n Hochschild homology from J(r) to J(r+n(r+1)) is zero. In degree zero ordinary trace gives the complex numbers at each fixed r.
- The calculation after taking the union over r, as well as that for decay faster than every power, is the point case of [Hexagon 2612.11875v1, Theorem 15.1](https://hexagonmath.org/abs/2612.11875v1). The repository lists Yingdi Qin as sponsor. The proof here adapts that paper's weighted categories, graph restriction and real form. Its different linearization argument uses finite labelled diagrams, splitting into cells and shifts. The quantitative control is before passing to the union. No comparison for liquid categories is assumed.
- After tensoring with a unital complex algebra A, relative trace induces an equivalence with the Hochschild complex of A over the complex numbers for the union and for faster-than-power decay. This holds with circle action. For fixed r, a class of degree n in the trace kernel on Hochschild or ordinary cyclic homology dies at exponent parameter (N+1)!(r+1)−1, where N=max(0,n). A finite diagram on the nonempty subsets of d+1 elements with alternating totalization allows N=max(0,n+d).
- The appendix gives a separate elementary argument in degree one over either the rationals or the complex numbers. It uses derivations and two maps on a countable pair of labels. It does not purport to deduce vanishing over the complex numbers in higher degrees.

The checks test the digit identities, tail telescoping and exponent recurrence only. The proof needs independent review. No priority claim.
