# Hill projections with two harmonics

Willy Nilsson with substantial AI assistance. Research draft for review. No priority claim or independent verification.

The seven-page note uses Theorem 2 and Lemma 3 of the companion **Inverse monodromy for confluent Heun equations and their degenerations**. In particular the trace estimate alone would be insufficient. The recessive solutions at the two ends measure the two entries of a nilpotent matrix at a periodic or antiperiodic endpoint.

- Theorem 1 gives necessary and sufficient conditions for a Schauder or Riesz basis of root functions of the finite-interval problem. It includes vanishing coefficients and the integer-square parameters excluded in [Djakov and Mityagin, Theorem 21](https://arxiv.org/abs/0911.3218v1). Root functions here may have arbitrary scaling.
- Theorem 2 covers simple spectral projections at all high energies, uniformly over real boundary angles. See [Veliev, Definition 2](https://arxiv.org/abs/1906.04912v2) for this notion of asymptotic spectrality. The note recovers his two-coefficient criterion as a special case.
- Theorem 3 and formula (11) describe angle averages. With both signs of frequency present, the larger norm of a high pair tends to one in every $L^p$ with $1\le p<2$. The second moment can be infinite. For the precise rate in (11) one needs the actual critical displacement, including its phase.

The potential has Fourier frequencies in $\{-4,-2,2,4\}$ on $[0,\pi]$. Values at multiple eigenvalues do not enter the angle averages. No conclusion is intended about low spectral singularities or global spectral resolutions on the line.

Run `python3 hill_numeric.py` with mpmath to reproduce `hill_numeric.txt`. The calculation uses finite Fourier matrices at the antiperiodic endpoint and compares two truncation lengths. The output shows the mean of two simple projection norms for the larger truncation, its ratio to (9), and the relative change between truncations. The checks are numerical and supply no certified error bounds for the infinite operator.

Typeset with `pdflatex hill.tex` twice.
